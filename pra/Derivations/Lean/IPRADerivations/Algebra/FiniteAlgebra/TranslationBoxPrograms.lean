import IPRADerivations.Core.QuaternaryTerms
import IPRADerivations.Algebra.FiniteAlgebra.TranslationTable

/-! # Packing and covering a finite translation table -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra

def pack (p : TranslationTable) (F U : PTm 2) : PTm 4 :=
  let z : PTm 4 := var 3
  inst3 p.op (inst3 p.op (inst2 U (var 2) z) (inst2 F (var 0) z) z) (var 1) z

def cover (p : TranslationTable) (G V : PTm 2) : PTm 4 :=
  let z : PTm 4 := var 3
  inst3 p.op (var 0) (inst3 p.op (inst2 V (var 2) z) (inst2 G (var 1) z) z) z

theorem pack_at (p : TranslationTable) (F U : PTm 2) (i j k : PTm 1) :
    inst4 (p.pack F U) i j k (var 0) = p.mul (p.mul (read U k) (read F i)) j := by
  change Syn.subst ![i,j,k,var 0] (p.pack F U) = _
  have last : (![i,j,k,var 0] : Fin 4 → PTm 1) 3 = var 0 := rfl
  simp only [last,pack,mul,read,subst_inst3,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem cover_at (p : TranslationTable) (G V : PTm 2) (i j k : PTm 1) :
    inst4 (p.cover G V) i j k (var 0) = p.mul i (p.mul (read V k) (read G j)) := by
  change Syn.subst ![i,j,k,var 0] (p.cover G V) = _
  have last : (![i,j,k,var 0] : Fin 4 → PTm 1) 3 = var 0 := rfl
  simp only [last,cover,mul,read,subst_inst3,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

#print axioms pack_at
#print axioms cover_at

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
