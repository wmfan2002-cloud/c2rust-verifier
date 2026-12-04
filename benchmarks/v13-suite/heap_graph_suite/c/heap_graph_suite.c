#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

typedef struct SNode {
    uint32_t val;
    struct SNode *next;
} SNode;

typedef struct LNode {
    uint32_t val;
    struct LNode *next;
} LNode;

typedef struct DNode {
    uint32_t val;
    struct DNode *prev;
    struct DNode *next;
} DNode;

typedef struct TNode {
    uint32_t val;
    struct TNode *left;
    struct TNode *right;
} TNode;

typedef struct Inner {
    uint32_t x;
    uint32_t y;
} Inner;

typedef struct Outer {
    Inner *left;
    Inner *right;
    uint32_t tag;
} Outer;

/* 1. Singly linked list sum (Option<&SNode>) */
uint32_t slist_sum(const SNode *head) {
    uint32_t acc = 0u;
    const SNode *cur = head;
    while (cur != NULL) {
        acc += cur->val;
        cur = cur->next;
    }
    return acc;
}

/* 2. Singly linked list in-place increment (Option<&mut SNode>) */
void slist_inc(SNode *head, uint32_t delta) {
    SNode *cur = head;
    while (cur != NULL) {
        cur->val += delta;
        cur = cur->next;
    }
}

/* 3. Singly linked list weighted sum (buggy Rust skips tail node) */
uint32_t slist_sum_bug(const SNode *head) {
    uint32_t acc = 7u;
    const SNode *cur = head;
    while (cur != NULL) {
        acc += cur->val;
        cur = cur->next;
    }
    return acc;
}

/* 4. Two-root raw linked list bump (disjoint + aliased_roots_2 + shared_tail_3) */
uint32_t slist_shared_tail_bump(LNode *a, LNode *b) {
    uint32_t s = 0u;
    LNode *p = a;
    while (p != NULL) {
        p->val += 1u;
        s += p->val;
        p = p->next;
    }
    LNode *q = b;
    while (q != NULL) {
        q->val += 2u;
        s += q->val;
        q = q->next;
    }
    return s;
}

/* 5. Two-root raw linked list bump (Rust has stale-read bug ONLY on shared_tail_3) */
uint32_t slist_shared_tail_bug(LNode *a, LNode *b) {
    uint32_t s = 11u;
    LNode *p = a;
    while (p != NULL) {
        p->val += 3u;
        s += p->val;
        p = p->next;
    }
    LNode *q = b;
    while (q != NULL) {
        q->val += 5u;
        s += q->val;
        q = q->next;
    }
    return s;
}

/* 6. Doubly linked list forward + prev back-pointer consistency sum */
uint32_t dlist_check_sum(DNode *head) {
    uint32_t acc = 0u;
    DNode *cur = head;
    while (cur != NULL) {
        acc += cur->val;
        if (cur->next != NULL && cur->next->prev == cur) {
            acc += 1u;
        }
        cur = cur->next;
    }
    return acc;
}

/* 7. Doubly linked list mid-node unlink & prev/next pointer rewrite */
void dlist_unlink_mid(DNode *head) {
    if (head == NULL || head->next == NULL) return;
    DNode *mid = head->next;
    DNode *tail = mid->next;
    head->next = tail;
    if (tail != NULL) {
        tail->prev = head;
    }
    mid->prev = NULL;
    mid->next = NULL;
}

/* 8. Recursive binary tree sum */
uint32_t btree_sum(const TNode *root) {
    if (root == NULL) return 0u;
    return root->val + btree_sum(root->left) + btree_sum(root->right);
}

/* 9. Recursive binary tree height */
uint32_t btree_height(const TNode *root) {
    if (root == NULL) return 0u;
    uint32_t lh = btree_height(root->left);
    uint32_t rh = btree_height(root->right);
    return 1u + (lh > rh ? lh : rh);
}

/* 10. Recursive binary tree in-place mirror */
void btree_mirror(TNode *root) {
    if (root == NULL) return;
    TNode *tmp = root->left;
    root->left = root->right;
    root->right = tmp;
    btree_mirror(root->left);
    btree_mirror(root->right);
}

/* 11. Recursive binary tree sum (Rust omits right subtree) */
uint32_t btree_sum_bug(const TNode *root) {
    if (root == NULL) return 13u;
    return root->val + btree_sum_bug(root->left) + btree_sum_bug(root->right);
}

/* 12. Nested heap struct read */
uint32_t nested_outer_sum(const Outer *o) {
    return o->left->x + o->left->y + o->right->x + o->right->y + o->tag;
}

/* 13. Nested heap struct constructor */
Outer *nested_outer_new(uint32_t a, uint32_t b) {
    Outer *o = (Outer *)malloc(sizeof(Outer));
    if (!o) return NULL;
    o->left = (Inner *)malloc(sizeof(Inner));
    o->right = (Inner *)malloc(sizeof(Inner));
    if (!o->left || !o->right) {
        free(o->left);
        free(o->right);
        free(o);
        return NULL;
    }
    o->left->x = a;
    o->left->y = b;
    o->right->x = a + 1u;
    o->right->y = b + 2u;
    o->tag = a ^ b;
    return o;
}

/* 14. Nested heap struct zero-leak destructor */
void nested_outer_free_ok(Outer *o) {
    free(o->left);
    free(o->right);
    free(o);
}

/* 15. Nested heap struct leaky destructor (SOUNDNESS NEGATIVE: leaks o->right) */
void nested_outer_free_leaky(Outer *o) {
    free(o->left);
    free(o);
}
