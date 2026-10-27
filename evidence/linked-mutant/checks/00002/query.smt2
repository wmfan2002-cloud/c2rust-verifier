; Generated from compiled LLVM IR. Scope and provenance in results.json.
(set-logic ALL)
(set-option :produce-models true)
(declare-fun arg0 () (_ BitVec 64))
(assert (and true (distinct (bvadd arg0 #b0000000000000000000000000000000000000000000000000000000000000011) (bvxor (bvadd arg0 #b0000000000000000000000000000000000000000000000000000000000000100) #b0000000000000000000000000000000000000000000000000000000000000111))))
(check-sat)
