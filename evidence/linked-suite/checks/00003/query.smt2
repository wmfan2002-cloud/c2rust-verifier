; Generated from compiled LLVM IR. Scope and provenance in results.json.
(set-logic ALL)
(set-option :produce-models true)
(declare-fun arg0 () (_ BitVec 64))
(assert (let ((_let_1 (bvxor (bvadd arg0 #b0000000000000000000000000000000000000000000000000000000000000011) #b0000000000000000000000000000000000000000000000000000000000000111))) (and true (distinct _let_1 _let_1))))
(check-sat)
