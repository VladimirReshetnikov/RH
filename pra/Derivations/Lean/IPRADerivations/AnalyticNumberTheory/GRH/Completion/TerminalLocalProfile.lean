import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEmbeddingUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedRatio
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalLattice
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedPower

/-! A nonsplit test for the norm q = det A. In a full local basis B
let Y represent the same prime-independent operator A^F. Dividing
row i of Y by p^Dᵢ must leave it integral at p. This proves that
F vₚ(q) dominates the sum of the Dᵢ even when the exponents have
different signs and the basis has a nonunit determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 645000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDirections

export LeanProofs.IPRA.Analysis.RationalPrimeDiagonal
  (factor body diagonal cumulative subst_factor subst_diagonal subst_cumulative
   raw lookup triangular ratio_one partial_product valuation)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDirections

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalProfile

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalArgmin (rationalEq_congr)
open RationalDeterminantPrimeIntegral (determinant_integral denominator_valuation_zero)
open RationalMatrixProductDeterminant (product determinant_product)
open RationalMonicPlaceIntegralCertificate (denominatorBit denominator_bit_sound)
open RationalPrimeValuation (ratio value nonzero value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open TerminalEmbeddingMean (total rows averaged)
open TerminalLocalDirections (diagonal ratio_one)
open TerminalLocalLattice (action determinant_eq)
open TerminalLocalPower (iterate valuations subst_iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (D : ZB) (p A m F B Y y : PTm n) :=
  action (operator A m F) B Y m ⋏ denominatorBit p (product (diagonal D p m y) Y m) m ≐ one

theorem original (p A m F B Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (act : Γ ⊢[PRAAx] action (operator A m F) B Y m) :
    Γ ⊢[PRAAx] nonzero (determinant Y m) ⋏
      ZT.eq (value p (determinant Y m)) (ZT.ofNat F*value p (determinant A m)) := by
  have power := valuations A m p zero zero F hp hn
  have base : Γ ⊢[PRAAx] determinant (operator A m F) m ≐
      determinant (iterate A m (ratio p zero zero) F) m := by
    unfold operator
    ipra_rw [ratio_one p] using [subst_determinant,subst_iterate]
  have e := rationalEq_congr (.eqRefl _) base (determinant_eq _ _ _ _ act)
  have v := congr_value p _ _ hp power.andE₁ e
  refine .andI v.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq v.andE₂,ZT.toZ_eq power.andE₂]
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZT.toZ,Q.mk_zero,map_zero]
  ring

private theorem integral (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] denominatorBit p A m ≐ one) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant A m)) := by
  have hv := denominator_valuation_zero p (determinant A m) hp
    (determinant_integral p A m hp (denominator_bit_sound _ _ _ h))
  let v := value p (determinant A m)
  change Γ ⊢[PRAAx] le (zero+v.neg) (v.pos+zero)
  exact le_congr ((zero_add _).eqTrans hv).eqSymm (.eqRefl _) (zero_le _)

theorem sound (D : ZB) (p A m F B Y y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (h : Γ ⊢[PRAAx] test D p A m F B Y y) :
    Γ ⊢[PRAAx] zle (D.sum m y) (ZT.ofNat F*value p (determinant A m)) := by
  let X := diagonal D p m y
  have shift := TerminalLocalDirections.valuation D p m y hp
  have start := original p A m F B Y hp hn h.andE₁
  have mul := value_multiply p (determinant X m) (determinant Y m) hp shift.andE₁ start.andE₁
  have v := congr_value p _ _ hp mul.andE₁ (determinant_product X Y m)
  have bound := integral p (product X Y m) m hp h.andE₂
  have e : Γ ⊢[PRAAx] ZT.eq (value p (determinant (product X Y m) m))
      (-(D.sum m y)+ZT.ofNat F*value p (determinant A m)) := by
    apply ZT.derive
    rw [ZT.toZ_eq v.andE₂,ZT.toZ_eq mul.andE₂,ZT.toZ_add,ZT.toZ_eq start.andE₂,
      ZT.toZ_add,ZT.toZ_eq shift.andE₂]
  ipra_zle zsl bound with -ZT.toZ_eq e

theorem corrected (D E : ZB) (p A m F B Y y : PTm n) (g : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (h : Γ ⊢[PRAAx] test D p A m F B Y y)
    (paid : Γ ⊢[PRAAx] rows D E one m y (ZT.ofNat F*g)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (m*F)*value p (determinant A m)))
      (ZT.ofNat m*(total E one m y-ZT.ofNat (m*F)*g)) := by
  have sum := averaged D E one m y _ paid
  have e : Γ ⊢[PRAAx] zle (ZT.ofNat m*(ZT.ofNat F*g)) (D.sum m y+total E one m y) :=
    zle_congr (by simp only [ZT.toZ_mul,ZT.toZ_ofNat,natEq (sum_one_body (Γ := Γ) m y)])
      (by rw [ZT.toZ_add,ZT.toZ_add,TerminalEmbeddingUnits.units]) sum
  have bound := sound _ _ _ _ _ _ _ _ hp hn h
  ipra_zle 𝔞 m*zsl e + 𝔞 m*zsl bound

#print axioms sound
#print axioms corrected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalProfile
