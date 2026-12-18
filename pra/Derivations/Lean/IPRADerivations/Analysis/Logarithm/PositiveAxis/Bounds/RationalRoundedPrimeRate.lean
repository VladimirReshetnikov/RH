import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrimeProductRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.Foundations.SignedFloorQuotient

/-! A repeated pair of prime products with exponents bounded by
signed floors. Clear the common exponent denominator only after
summing the individual costs. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_le_quotient)
open Products (fact)
open RationalPolynomialDiagonal (pairedAmount)
open RationalSupMetric (numeratorOf denominatorOf)

variable {Γ : List (Fm PTm 1)} {d M L N : PTm 1}

theorem quotient_weight (u w : PTm 2) (N : PTm 1) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (d*ap2 (sumF (quo u (Syn.shift d)*w)) N (var 0))
      (ap2 (sumF (u*w)) N (var 0)) := by
  ipra_sum_lin on N [hi] with [hd]
  simp only [inst2_vars]
  ipra_le 𝔞 w * sl (Division.mul_quo_le (x := u) (Common.pos_of_one_le hd))

theorem under_rounded_pair (g a : ZT 2) (k : PTm 1)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*N) L)
    (hg : Γ.map Fm.shift ⊢[PRAAx] zle g (zfloor a (Syn.shift d))) :
    let q := pairedAmount g g (var 0) N k
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) (d*(M*fact L))
      (ZT.ofNat (two*k*ap2 (sumF (a.pos*primeWeight M L)) N (var 0))) := by
  intro q
  let u := quo a.pos (Syn.shift d)
  have hF := Common.one_le_mul _ _ hm (GammaEulerMesh.factorial_positive (Γ := Γ) L)
  have rate := prime_product_harmonic u N M L hm hl
  have bound : Γ.map Fm.shift ⊢[PRAAx] zle g (ZT.ofNat u) := by
    have pos : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift d) := by simpa [Fm.shift,one,Syn.shift] using hd.shift
    have h := zfloor_le_quotient a pos
    dsimp only [u]
    ipra_zle zsl hg + zsl h
  have read : g.subst ![var 0, (var 1 : PTm 2)] = g := by
    change (⟨inst2 g.pos (var 0) (var 1),inst2 g.neg (var 0) (var 1)⟩ : ZT 2) = g
    rw [inst2_vars,inst2_vars]
  have pair := under_paired_amount g u (var 0) N k hF (by
    ipra_enter [_hp,_hi]
    rw [read,inst2_vars]
    exact bound.wk.wk) rate
  apply under_scaled hF (Common.one_le_mul _ _ hd hF) pair
  have cost := quotient_weight a.pos (primeWeight M L) N hd
  dsimp only [u]
  ipra_zle 𝔞 (two*k*(M*fact L))*sl cost

#print axioms quotient_weight
#print axioms under_rounded_pair

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
