#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include "yaml.h"

typedef struct {
    int32_t status;
    int64_t ret_code;
    uint64_t out_hash;
    uint32_t out_len;
    uint8_t preview[64];
    char note[128];
} DiffOutcome;

static uint64_t fnv64_feed(uint64_t h, const void *p, size_t n) {
    const uint8_t *b = (const uint8_t *)p;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)b[i];
        h *= 1099511628211ULL;
    }
    return h;
}

/* Adapts upstream libyaml / unsafe-libyaml OSS-Fuzz scan + parse + load targets */
void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    uint64_t h = 14695981039346656037ULL;
    uint8_t pv[64];
    size_t pv_len = 0;
    int64_t total_items = 0;

    /* 1. Upstream fuzz_targets/scan.rs equivalent */
    {
        yaml_parser_t parser;
        yaml_token_t token;
        if (yaml_parser_initialize(&parser)) {
            yaml_parser_set_input_string(&parser, data, size);
            int guard = 0;
            while (guard++ < 2048 && yaml_parser_scan(&parser, &token)) {
                uint32_t t = (uint32_t)token.type;
                h = fnv64_feed(h, &t, sizeof(t));
                if (pv_len < 24) pv[pv_len++] = (uint8_t)(t & 0xff);
                total_items++;
                int done = (token.type == YAML_STREAM_END_TOKEN);
                yaml_token_delete(&token);
                if (done) break;
            }
            uint32_t err = (uint32_t)parser.error;
            h = fnv64_feed(h, &err, sizeof(err));
            yaml_parser_delete(&parser);
        }
    }

    /* 2. Upstream fuzz_targets/parse.rs equivalent */
    {
        yaml_parser_t parser;
        yaml_event_t event;
        if (yaml_parser_initialize(&parser)) {
            yaml_parser_set_input_string(&parser, data, size);
            int guard = 0;
            while (guard++ < 2048 && yaml_parser_parse(&parser, &event)) {
                uint32_t t = (uint32_t)event.type;
                h = fnv64_feed(h, &t, sizeof(t));
                if (event.type == YAML_SCALAR_EVENT && event.data.scalar.value) {
                    h = fnv64_feed(h, event.data.scalar.value, event.data.scalar.length);
                }
                if (pv_len < 48) pv[pv_len++] = (uint8_t)(t & 0xff);
                total_items++;
                int done = (event.type == YAML_STREAM_END_EVENT);
                yaml_event_delete(&event);
                if (done) break;
            }
            uint32_t err = (uint32_t)parser.error;
            h = fnv64_feed(h, &err, sizeof(err));
            yaml_parser_delete(&parser);
        }
    }

    /* 3. Upstream fuzz_targets/load.rs equivalent */
    {
        yaml_parser_t parser;
        yaml_document_t doc;
        if (yaml_parser_initialize(&parser)) {
            yaml_parser_set_input_string(&parser, data, size);
            int guard = 0;
            while (guard++ < 128 && yaml_parser_load(&parser, &doc)) {
                yaml_node_t *root = yaml_document_get_root_node(&doc);
                uint8_t has_root = root ? 1u : 0u;
                h = fnv64_feed(h, &has_root, 1);
                if (root) {
                    uint32_t rt = (uint32_t)root->type;
                    h = fnv64_feed(h, &rt, sizeof(rt));
                    if (pv_len < 64) pv[pv_len++] = (uint8_t)(rt & 0xff);
                    total_items++;
                }
                yaml_document_delete(&doc);
                if (!root) break;
            }
            uint32_t err = (uint32_t)parser.error;
            h = fnv64_feed(h, &err, sizeof(err));
            yaml_parser_delete(&parser);
        }
    }

    out->status = 0;
    out->ret_code = total_items;
    out->out_hash = h;
    out->out_len = (uint32_t)pv_len;
    if (pv_len > 0) memcpy(out->preview, pv, pv_len);
}
