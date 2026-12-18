import IPRADerivations.Foundations.RuntimePermutationInvolution
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Reindex a bounded signed sum by a left-invertible map -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedReindex

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFiniteInvolution
  (boundedLeftInverse involutionMappedBody involution_mapped_at sum_reindex_left_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x y : PTm n} {p q : PTm 2} {f g : ZB}

private def mapped (f : ZB) (p : PTm 2) : ZB :=
  ⟨involutionMappedBody f.pos p,involutionMappedBody f.neg p⟩

private theorem mapped_at (f : ZB) (p : PTm 2) (i x : PTm n) :
    (mapped f p).val i x = f.val (inst2 p i x) x := by
  simp only [mapped,ZB.val,involution_mapped_at]

theorem sum_eq (h : Γ ⊢[PRAAx] boundedLeftInverse p q N x)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (inst2 p (var 0) (Syn.shift x)) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N x) (g.sum N y) := by
  have a : Γ ⊢[PRAAx] ZT.eq ((mapped f p).sum N x) (f.sum N x) :=
    ZT.eq_of_parts (sum_reindex_left_inverse _ _ _ _ _ h) (sum_reindex_left_inverse _ _ _ _ _ h)
  apply ZT.derive
  rw [← ZT.toZ_eq a]
  apply ZB.toZ_sum_congr
  ipra_enter [hi]
  rw [mapped_at]
  exact e.allOpen.wk.impE hi

#print axioms sum_eq

end LeanProofs.IPRA.Foundations.SignedReindex
