import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurMajorant

/-! # A finite cut kernel and the two weighted energies

The quadrature mass and both cutoffs are common factors. A pair of
opposite weights may cancel exactly or merely dominate the square
of the scale used for the amplitude. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {N x i D R : PTm n}

structure CutPair where
  base : PTm 2
  left : PTm 2
  right : PTm 2
  common : PTm 2
  forward : PTm 2
  reverse : PTm 2

namespace CutPair

def amplitude (s : CutPair) := s.base*s.left*s.right*s.common
def first (s : CutPair) := s.base*pw s.left two*s.forward
def second (s : CutPair) := s.base*pw s.right two*s.reverse

def ratios (s : CutPair) (N x D R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (Syn.shift D*pw (inst2 s.common (var 0) (Syn.shift x)) two)
      (inst2 s.forward (var 0) (Syn.shift x)*inst2 s.reverse (var 0) (Syn.shift x)*Syn.shift R))

ipra_subst ratios [Syn.shift_subst,Syn.subst_shift]

private theorem point (a l r : PTm n) {u v p : PTm n}
    (h : Γ ⊢[PRAAx] le (D*pw p two) (u*v*R)) :
    Γ ⊢[PRAAx] le (D*pw (a*l*r*p) two) (a*pw l two*u*(a*pw r two*v)*R) :=
  le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_right (pw (a*l*r) two) h)

private theorem inst_square (l : PTm 2) (i x : PTm n) :
    inst2 (pw l two) i x = pw (inst2 l i x) two := by simp [inst2,two]

theorem dominates (s : CutPair) (h : Γ ⊢[PRAAx] s.ratios N x D R) :
    Γ ⊢[PRAAx] majorant s.amplitude s.first s.second N x x x D R := by
  unfold majorant
  ipra_enter [hi] using [subst_inst2]
  simp only [amplitude,first,second,LeanProofs.IPRA.Probability.Expectation.inst2_mul',inst_square]
  exact point _ _ _ (h.allOpen.wk.impE hi)

theorem estimate (s : CutPair) (h : Γ ⊢[PRAAx] s.ratios N x D R) :
    Γ ⊢[PRAAx] le (D*pw (ap2 (sumF s.amplitude) N x) two)
      (ap2 (sumF s.first) N x*ap2 (sumF s.second) N x*R) :=
  majorant_sum (s.dominates h)

#print axioms estimate

end CutPair
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
