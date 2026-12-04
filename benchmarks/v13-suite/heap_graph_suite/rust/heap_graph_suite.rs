pub struct SNode {
    pub val: u32,
    pub next: Option<Box<SNode>>,
}

pub struct LNode {
    pub val: u32,
    pub next: *mut LNode,
}

pub struct DNode {
    pub val: u32,
    pub prev: *mut DNode,
    pub next: *mut DNode,
}

pub struct TNode {
    pub val: u32,
    pub left: Option<Box<TNode>>,
    pub right: Option<Box<TNode>>,
}

pub struct Inner {
    pub x: u32,
    pub y: u32,
}

pub struct Outer {
    pub left: Box<Inner>,
    pub right: Box<Inner>,
    pub tag: u32,
}

pub fn slist_sum(head: Option<&SNode>) -> u32 {
    let mut acc: u32 = 0;
    let mut cur = head;
    while let Some(node) = cur {
        acc = acc.wrapping_add(node.val);
        cur = node.next.as_deref();
    }
    acc
}

pub fn slist_inc(head: Option<&mut SNode>, delta: u32) {
    let mut cur = head;
    while let Some(node) = cur {
        node.val = node.val.wrapping_add(delta);
        cur = node.next.as_deref_mut();
    }
}

pub fn slist_sum_bug(head: Option<&SNode>) -> u32 {
    // Bug: skips the tail node when next is None
    let mut acc: u32 = 7;
    let mut cur = head;
    while let Some(node) = cur {
        if node.next.is_some() {
            acc = acc.wrapping_add(node.val);
        }
        cur = node.next.as_deref();
    }
    acc
}

pub unsafe fn slist_shared_tail_bump(a: *mut LNode, b: *mut LNode) -> u32 {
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

pub unsafe fn slist_shared_tail_bug(a: *mut LNode, b: *mut LNode) -> u32 {
    // Bug: caches b->next->val before mutating list a, diverging ONLY on shared_tail_3!
    let mut s: u32 = 11;
    let b_next_old = if !b.is_null() && !(*b).next.is_null() { (*(*b).next).val } else { 0 };
    let mut p = a;
    while !p.is_null() {
        (*p).val = (*p).val.wrapping_add(3);
        s = s.wrapping_add((*p).val);
        p = (*p).next;
    }
    let mut q = b;
    let mut idx: u32 = 0;
    while !q.is_null() {
        if idx == 1 && b != a {
            (*q).val = b_next_old.wrapping_add(5);
        } else {
            (*q).val = (*q).val.wrapping_add(5);
        }
        s = s.wrapping_add((*q).val);
        q = (*q).next;
        idx += 1;
    }
    s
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

pub unsafe fn dlist_unlink_mid(head: *mut DNode) {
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

pub fn btree_sum(root: Option<&TNode>) -> u32 {
    match root {
        None => 0,
        Some(n) => n.val.wrapping_add(btree_sum(n.left.as_deref())).wrapping_add(btree_sum(n.right.as_deref())),
    }
}

pub fn btree_height(root: Option<&TNode>) -> u32 {
    match root {
        None => 0,
        Some(n) => {
            let lh = btree_height(n.left.as_deref());
            let rh = btree_height(n.right.as_deref());
            1u32.wrapping_add(if lh > rh { lh } else { rh })
        }
    }
}

pub fn btree_mirror(root: Option<&mut TNode>) {
    if let Some(n) = root {
        core::mem::swap(&mut n.left, &mut n.right);
        btree_mirror(n.left.as_deref_mut());
        btree_mirror(n.right.as_deref_mut());
    }
}

pub fn btree_sum_bug(root: Option<&TNode>) -> u32 {
    // Bug: ignores right subtree
    match root {
        None => 13,
        Some(n) => n.val.wrapping_add(btree_sum_bug(n.left.as_deref())),
    }
}

pub fn nested_outer_sum(o: &Outer) -> u32 {
    o.left.x
        .wrapping_add(o.left.y)
        .wrapping_add(o.right.x)
        .wrapping_add(o.right.y)
        .wrapping_add(o.tag)
}

pub fn nested_outer_new(a: u32, b: u32) -> Box<Outer> {
    Box::new(Outer {
        left: Box::new(Inner { x: a, y: b }),
        right: Box::new(Inner { x: a.wrapping_add(1), y: b.wrapping_add(2) }),
        tag: a ^ b,
    })
}

pub fn nested_outer_free_ok(o: Box<Outer>) {
    drop(o);
}

pub fn nested_outer_free_leaky(o: Box<Outer>) {
    drop(o);
}
