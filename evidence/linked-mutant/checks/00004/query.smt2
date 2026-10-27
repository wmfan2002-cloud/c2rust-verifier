; Generated from compiled LLVM IR. Scope and provenance in results.json.
(set-logic ALL)
(set-option :produce-models true)
(declare-fun arg0 () (_ BitVec 64))
(assert (and true (distinct (bvxor (bvadd arg0 #b0000000000000000000000000000000000000000000000000000000000000011) #b0000000000000000000000000000000000000000000000000000000000000111) (bvadd arg0 #b0000000000000000000000000000000000000000000000000000000000000100))))
(check-sat)
