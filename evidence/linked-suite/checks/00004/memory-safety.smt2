; Generated from compiled LLVM IR. Scope and provenance in results.json.
(set-logic ALL)
(set-option :produce-models true)
(declare-fun arg0 () (_ BitVec 64))
(assert (let ((_let_1 (and (and true true) true))) (and true (not (and (and true (and _let_1 true)) (and true _let_1))))))
(check-sat)
