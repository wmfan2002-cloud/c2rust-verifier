"""v1.3 Tests for Pillar B: Advanced Bounded Heap Graph Verification."""
from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from automatch.extract import extract_pair
from automatch.pipeline import main as pipeline_main
from automatch.verify import _ADVANCED_MEMORY_CTX, verify_pair


def _write_files(root: Path, files: dict[str, str]) -> Path:
    root.mkdir(parents=True, exist_ok=True)
    for rel, text in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    return root


class HeapGraphV13Tests(unittest.TestCase):
    def test_singly_linked_list_sum_increment_and_buggy_refutation(self):
        """Singly linked lists (safe Option<Box<Node>>): sum and in-place increment
        prove across bounded acyclic list topologies; buggy sum is caught as DIFFERENT."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "slist.c": """
#include <stdint.h>
#include <stddef.h>

typedef struct SNode {
    uint32_t val;
    struct SNode *next;
} SNode;

uint32_t list_sum(const SNode *head) {
    uint32_t acc = 0u;
    const SNode *cur = head;
    while (cur != NULL) {
        acc += cur->val;
        cur = cur->next;
    }
    return acc;
}

void list_inc(SNode *head, uint32_t delta) {
    SNode *cur = head;
    while (cur != NULL) {
        cur->val += delta;
        cur = cur->next;
    }
}

uint32_t list_sum_buggy(const SNode *head) {
    uint32_t acc = 0u;
    const SNode *cur = head;
    while (cur != NULL) {
        acc += cur->val;
        cur = cur->next;
    }
    return acc;
}
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
pub struct SNode {
    pub val: u32,
    pub next: Option<Box<SNode>>,
}

pub fn list_sum(head: Option<&SNode>) -> u32 {
    let mut acc: u32 = 0;
    let mut cur = head;
    while let Some(node) = cur {
        acc = acc.wrapping_add(node.val);
        cur = node.next.as_deref();
    }
    acc
}

pub fn list_inc(head: Option<&mut SNode>, delta: u32) {
    let mut cur = head;
    while let Some(node) = cur {
        node.val = node.val.wrapping_add(delta);
        cur = node.next.as_deref_mut();
    }
}

pub fn list_sum_buggy(head: Option<&SNode>) -> u32 {
    // Bug: skips the tail node when next is None
    let mut acc: u32 = 0;
    let mut cur = head;
    while let Some(node) = cur {
        if node.next.is_some() {
            acc = acc.wrapping_add(node.val);
        }
        cur = node.next.as_deref();
    }
    acc
}
"""
                },
            )
            out = t / "out"
            rc = pipeline_main(
                [
                    "--project",
                    "slist_v13",
                    "--c-root",
                    str(c_root),
                    "--rust-root",
                    str(r_root),
                    "--out",
                    str(out),
                    "--k",
                    "1",
                    "--rounds",
                    "1",
                    "--permutations",
                    "2",
                    "--memory-max-elements",
                    "1",
                    "--timeout",
                    "40",
                    "--compositional",
                    "--advanced-memory",
                ]
            )
            self.assertEqual(rc, 0)
            results = {r["c_name"]: r for r in json.loads((out / "results.json").read_text())}
            self.assertEqual(results["list_sum"]["status"], "PROVED_SCOPED_CANDIDATE", results["list_sum"])
            self.assertEqual(results["list_inc"]["status"], "PROVED_SCOPED_CANDIDATE", results["list_inc"])
            self.assertEqual(results["list_sum_buggy"]["status"], "CANDIDATE_DIFFERENCES", results["list_sum_buggy"])

            cov = json.loads((out / "verification-coverage.json").read_text())
            self.assertGreaterEqual(cov["functions_with_heap_graph_proof"], 2)

    def test_singly_linked_list_shared_tail_aliasing_positive_and_negative(self):
        """Two-root raw-pointer linked lists check aliased_roots_2 and shared_tail_3:
        equivalent pointer-chain mutation proves; shared-tail aliasing bug is caught as DIFFERENT."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "shared_list.c": """
#include <stdint.h>
#include <stddef.h>

typedef struct LNode {
    uint32_t val;
    struct LNode *next;
} LNode;

uint32_t bump_both(LNode *a, LNode *b) {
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

uint32_t bump_both_buggy(LNode *a, LNode *b) {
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
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
pub struct LNode {
    pub val: u32,
    pub next: *mut LNode,
}

pub unsafe fn bump_both(a: *mut LNode, b: *mut LNode) -> u32 {
    let mut s: u32 = 0;
    let mut p = a;
    while !p.is_null() {
        (*p).val = (*p).val.wrapping_add(1);
        s = s.wrapping_add((*p).val);
        p = (*p).next;
    }
    let mut q = b;
    while !q.is_null() {
        (*q).val = (*q).val.wrapping_add(2);
        s = s.wrapping_add((*q).val);
        q = (*q).next;
    }
    s
}

pub unsafe fn bump_both_buggy(a: *mut LNode, b: *mut LNode) -> u32 {
    // Bug: if b is non-null and b != a, assumes tails cannot alias and writes *b->next using stale read!
    let mut s: u32 = 0;
    let mut p = a;
    let b_next_old = if !b.is_null() && !(*b).next.is_null() { (*(*b).next).val } else { 0 };
    while !p.is_null() {
        (*p).val = (*p).val.wrapping_add(1);
        s = s.wrapping_add((*p).val);
        p = (*p).next;
    }
    let mut q = b;
    let mut idx: u32 = 0;
    while !q.is_null() {
        if idx == 1 && b != a {
            (*q).val = b_next_old.wrapping_add(2);
        } else {
            (*q).val = (*q).val.wrapping_add(2);
        }
        s = s.wrapping_add((*q).val);
        q = (*q).next;
        idx += 1;
    }
    s
}
"""
                },
            )
            out = t / "out"
            rc = pipeline_main(
                [
                    "--project",
                    "shared_list_v13",
                    "--c-root",
                    str(c_root),
                    "--rust-root",
                    str(r_root),
                    "--out",
                    str(out),
                    "--k",
                    "1",
                    "--rounds",
                    "1",
                    "--permutations",
                    "2",
                    "--memory-max-elements",
                    "1",
                    "--timeout",
                    "45",
                    "--compositional",
                    "--advanced-memory",
                ]
            )
            self.assertEqual(rc, 0)
            results = {r["c_name"]: r for r in json.loads((out / "results.json").read_text())}
            self.assertEqual(results["bump_both"]["status"], "PROVED_SCOPED_CANDIDATE", results["bump_both"])
            self.assertEqual(results["bump_both_buggy"]["status"], "CANDIDATE_DIFFERENCES", results["bump_both_buggy"])

            # Verify shared_tail_3 topology was checked in bump_both and triggered the bug in bump_both_buggy!
            ok_att = next(a for a in results["bump_both"]["attempts"] if a["verification"]["status"] == "PROVED_SCOPED")
            ok_topos = {e.get("topology") for e in ok_att["verification"]["extent_results"]}
            self.assertIn("shared_tail_3", ok_topos)
            self.assertIn("aliased_roots_2", ok_topos)

            bug_att = next(a for a in results["bump_both_buggy"]["attempts"] if a["verification"]["status"] == "DIFFERENT")
            self.assertEqual(bug_att["verification"]["counterexample"].get("topology"), "shared_tail_3")

    def test_doubly_linked_list_bidirectional_traversal_and_unlink(self):
        """Doubly linked list: verifies forward+prev consistency check and mid-node unlink
        including prev/next pointer-edge rewrites and interior pointer aliasing."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "dlist.c": """
#include <stdint.h>
#include <stddef.h>

typedef struct DNode {
    uint32_t val;
    struct DNode *prev;
    struct DNode *next;
} DNode;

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

void dlist_unlink_second(DNode *head) {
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
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
pub struct DNode {
    pub val: u32,
    pub prev: *mut DNode,
    pub next: *mut DNode,
}

pub unsafe fn dlist_check_sum(head: *mut DNode) -> u32 {
    let mut acc: u32 = 0;
    let mut cur = head;
    while !cur.is_null() {
        acc = acc.wrapping_add((*cur).val);
        let nxt = (*cur).next;
        if !nxt.is_null() && (*nxt).prev == cur {
            acc = acc.wrapping_add(1);
        }
        cur = nxt;
    }
    acc
}

pub unsafe fn dlist_unlink_second(head: *mut DNode) {
    if head.is_null() || (*head).next.is_null() {
        return;
    }
    let mid = (*head).next;
    let tail = (*mid).next;
    (*head).next = tail;
    if !tail.is_null() {
        (*tail).prev = head;
    }
    (*mid).prev = core::ptr::null_mut();
    (*mid).next = core::ptr::null_mut();
}
"""
                },
            )
            out = t / "out"
            rc = pipeline_main(
                [
                    "--project",
                    "dlist_v13",
                    "--c-root",
                    str(c_root),
                    "--rust-root",
                    str(r_root),
                    "--out",
                    str(out),
                    "--k",
                    "1",
                    "--rounds",
                    "1",
                    "--permutations",
                    "2",
                    "--memory-max-elements",
                    "1",
                    "--timeout",
                    "45",
                    "--compositional",
                    "--advanced-memory",
                ]
            )
            self.assertEqual(rc, 0)
            results = {r["c_name"]: r for r in json.loads((out / "results.json").read_text())}
            self.assertEqual(results["dlist_check_sum"]["status"], "PROVED_SCOPED_CANDIDATE", results["dlist_check_sum"])
            self.assertEqual(results["dlist_unlink_second"]["status"], "PROVED_SCOPED_CANDIDATE", results["dlist_unlink_second"])

    def test_binary_tree_recursive_sum_height_mirror_and_bug_detection(self):
        """Binary trees (recursive self-calls on safe Option<Box<TNode>>): proves
        tree_sum, tree_height, and mutating tree_mirror; refutes subtree-skipping bug."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "btree.c": """
#include <stdint.h>
#include <stddef.h>

typedef struct TNode {
    uint32_t val;
    struct TNode *left;
    struct TNode *right;
} TNode;

uint32_t tree_sum(const TNode *root) {
    if (root == NULL) return 0u;
    return root->val + tree_sum(root->left) + tree_sum(root->right);
}

uint32_t tree_height(const TNode *root) {
    if (root == NULL) return 0u;
    uint32_t lh = tree_height(root->left);
    uint32_t rh = tree_height(root->right);
    return 1u + (lh > rh ? lh : rh);
}

void tree_mirror(TNode *root) {
    if (root == NULL) return;
    TNode *tmp = root->left;
    root->left = root->right;
    root->right = tmp;
    tree_mirror(root->left);
    tree_mirror(root->right);
}

uint32_t tree_sum_buggy(const TNode *root) {
    if (root == NULL) return 0u;
    return root->val + tree_sum_buggy(root->left) + tree_sum_buggy(root->right);
}
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
pub struct TNode {
    pub val: u32,
    pub left: Option<Box<TNode>>,
    pub right: Option<Box<TNode>>,
}

pub fn tree_sum(root: Option<&TNode>) -> u32 {
    match root {
        None => 0,
        Some(n) => n.val.wrapping_add(tree_sum(n.left.as_deref())).wrapping_add(tree_sum(n.right.as_deref())),
    }
}

pub fn tree_height(root: Option<&TNode>) -> u32 {
    match root {
        None => 0,
        Some(n) => {
            let lh = tree_height(n.left.as_deref());
            let rh = tree_height(n.right.as_deref());
            1u32.wrapping_add(if lh > rh { lh } else { rh })
        }
    }
}

pub fn tree_mirror(root: Option<&mut TNode>) {
    if let Some(n) = root {
        core::mem::swap(&mut n.left, &mut n.right);
        tree_mirror(n.left.as_deref_mut());
        tree_mirror(n.right.as_deref_mut());
    }
}

pub fn tree_sum_buggy(root: Option<&TNode>) -> u32 {
    // Bug: forgets to sum right subtree!
    match root {
        None => 0,
        Some(n) => n.val.wrapping_add(tree_sum_buggy(n.left.as_deref())),
    }
}
"""
                },
            )
            out = t / "out"
            rc = pipeline_main(
                [
                    "--project",
                    "btree_v13",
                    "--c-root",
                    str(c_root),
                    "--rust-root",
                    str(r_root),
                    "--out",
                    str(out),
                    "--k",
                    "1",
                    "--rounds",
                    "1",
                    "--permutations",
                    "2",
                    "--memory-max-elements",
                    "1",
                    "--timeout",
                    "45",
                    "--compositional",
                    "--advanced-memory",
                ]
            )
            self.assertEqual(rc, 0)
            results = {r["c_name"]: r for r in json.loads((out / "results.json").read_text())}
            self.assertEqual(results["tree_sum"]["status"], "PROVED_SCOPED_CANDIDATE", results["tree_sum"])
            self.assertEqual(results["tree_height"]["status"], "PROVED_SCOPED_CANDIDATE", results["tree_height"])
            self.assertEqual(results["tree_mirror"]["status"], "PROVED_SCOPED_CANDIDATE", results["tree_mirror"])
            self.assertEqual(results["tree_sum_buggy"]["status"], "CANDIDATE_DIFFERENCES", results["tree_sum_buggy"])

    def test_nested_heap_structs_construct_destruct_and_leak_rejection(self):
        """Nested heap structs (Outer -> Box<Inner>): proves read, Box<Outer> constructor,
        and zero-leak Box<Outer> destructor; REJECTS leaky C destructor with memory_leak!"""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "nested.c": """
#include <stdint.h>
#include <stdlib.h>

typedef struct Inner {
    uint32_t x;
    uint32_t y;
} Inner;

typedef struct Outer {
    Inner *left;
    Inner *right;
    uint32_t tag;
} Outer;

uint32_t outer_sum(const Outer *o) {
    return o->left->x + o->left->y + o->right->x + o->right->y + o->tag;
}

Outer *outer_new(uint32_t a, uint32_t b) {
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

void outer_free_ok(Outer *o) {
    free(o->left);
    free(o->right);
    free(o);
}

void outer_free_leaky(Outer *o) {
    free(o->left);
    // BUG: leaks o->right!
    free(o);
}
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
pub struct Inner {
    pub x: u32,
    pub y: u32,
}

pub struct Outer {
    pub left: Box<Inner>,
    pub right: Box<Inner>,
    pub tag: u32,
}

pub fn outer_sum(o: &Outer) -> u32 {
    o.left.x.wrapping_add(o.left.y).wrapping_add(o.right.x).wrapping_add(o.right.y).wrapping_add(o.tag)
}

pub fn outer_new(a: u32, b: u32) -> Box<Outer> {
    Box::new(Outer {
        left: Box::new(Inner { x: a, y: b }),
        right: Box::new(Inner { x: a.wrapping_add(1), y: b.wrapping_add(2) }),
        tag: a ^ b,
    })
}

pub fn outer_free_ok(o: Box<Outer>) {
    drop(o);
}

pub fn outer_free_leaky(o: Box<Outer>) {
    drop(o);
}
"""
                },
            )
            out = t / "out"
            rc = pipeline_main(
                [
                    "--project",
                    "nested_v13",
                    "--c-root",
                    str(c_root),
                    "--rust-root",
                    str(r_root),
                    "--out",
                    str(out),
                    "--k",
                    "1",
                    "--rounds",
                    "1",
                    "--permutations",
                    "2",
                    "--memory-max-elements",
                    "1",
                    "--timeout",
                    "45",
                    "--compositional",
                    "--advanced-memory",
                ]
            )
            self.assertEqual(rc, 0)
            results = {r["c_name"]: r for r in json.loads((out / "results.json").read_text())}
            self.assertEqual(results["outer_sum"]["status"], "PROVED_SCOPED_CANDIDATE", results["outer_sum"])
            self.assertEqual(results["outer_new"]["status"], "PROVED_SCOPED_CANDIDATE", results["outer_new"])
            self.assertEqual(results["outer_free_ok"]["status"], "PROVED_SCOPED_CANDIDATE", results["outer_free_ok"])
            # CRITICAL SOUNDNESS: leaky destructor MUST NOT be proved!
            self.assertEqual(results["outer_free_leaky"]["status"], "UNKNOWN", results["outer_free_leaky"])
            leak_reasons = [a["verification"].get("reason", "") for a in results["outer_free_leaky"]["attempts"]]
            self.assertTrue(any("memory_leak" in r for r in leak_reasons), leak_reasons)


if __name__ == "__main__":
    unittest.main()
