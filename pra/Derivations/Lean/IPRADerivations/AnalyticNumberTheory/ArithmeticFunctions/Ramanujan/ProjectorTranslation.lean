import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ProjectorConstantVector
import IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity

/-! # Invariance of the Ramanujan projector under addition of a constant

For N ≥ 2 the same rational offset can be removed from every input
coordinate. The two projected vectors have equal packed codes. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.InductTactics (subst_up_shift_raw)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (add_congr)
open RationalArithmetic (add subst_add)
open RationalNormalForm (wellFormed normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N c : PTm n}

theorem rationalProjector_translate_at (A X Y : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hc : Γ ⊢[PRAAx] lt c N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift X) (var 0) ≐ add (Syn.shift A) (entry (Syn.shift Y) (var 0)))) :
    Γ ⊢[PRAAx] rationalCoordinate (cyclicTensor N) N (rationalProjector N) X c ≐
      rationalCoordinate (cyclicTensor N) N (rationalProjector N) Y c := by
  let K := sequence (var 1) N A
  have hK : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift K) (var 0) ≐ Syn.shift A) := by
    ipra_enter [hi] using [K,subst_sequence]
    exact sequence_decode (var 1) hi
  have wf : Γ ⊢[PRAAx] wellFormed (rationalCoordinate (cyclicTensor N) N (rationalProjector N) Y c) :=
    RationalFiniteSum.sum_well_formed _ _ _
  refine ipra_chain [
    rational_coordinate_congr_right (cyclicTensor N) N (rationalProjector N) X (rationalAdd N K Y) c ?_,
    rational_coordinate_add_right _ _ _ K Y c,
    add_congr (rationalProjector_annihilate_constant A K hn hc hK) (.eqRefl _),
    RationalDivision.add_zero_left _, normalize_fixed_point _ wf]
  ipra_bind i hi shifting [N,K,Y] using [subst_rationalAdd]
  exact ipra_chain [
    h.allOpen.wk.impE hi,
    add_congr (hK.allOpen.wk.impE hi).eqSymm (.eqRefl _),
    ← rational_add_at N' K' Y' i hi]

theorem rationalProjector_translate (A X Y : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift X) (var 0) ≐ add (Syn.shift A) (entry (Syn.shift Y) (var 0)))) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor N) N (rationalProjector N) X ≐
      rationalProduct (cyclicTensor N) N (rationalProjector N) Y := by
  refine packed_vectors_eq_of_entries N _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind j hj with [hn,h] shifting [A,X,Y] using
    [subst_rationalProduct,subst_cyclicTensor,subst_rationalProjector,subst_entry,subst_add,subst_up_shift_raw]
  exact ipra_chain [
    rational_product_at _ _ _ X' j hj,
    rationalProjector_translate_at A' X' Y' hn hj h,
    ← rational_product_at _ _ _ Y' j hj]

#print axioms rationalProjector_translate_at
#print axioms rationalProjector_translate

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
