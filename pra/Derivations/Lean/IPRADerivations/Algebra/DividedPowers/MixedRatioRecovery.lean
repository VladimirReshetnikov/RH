import IPRADerivations.Algebra.DividedPowers.MixedRatioInitial
import IPRADerivations.Algebra.DividedPowers.MixedRatioSpecial
import IPRADerivations.Algebra.DividedPowers.OrdinaryDilationRoot

/-! # Recover the ratio at 1 + α

When α² = −δ, the ratio for the product (1 + α)α supplies
the second copy of the δ-th power. Cancel the two principal
factors and recover the original ratio by the coprime power law. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [ModularCoefficients] (c : TableContext Γ)

theorem mixed_ratio_recovery (p k X T α δ : PTm n)
    (hq : c.q = pw p k) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hn : Γ ⊢[PRAAx] le one c.N)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hδ : Γ ⊢[PRAAx] neg (dvd p δ))
    (ht : Principal c T)
    (hα : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) α ≐ α)
    (sqα : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
      coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ))
    (pair : ThetaPair c X T α (coeffScalar c.q c.F c.R c.S δ))
    (dx : IsDilation c p (ofJet c X))
    (base : IsDilation c p (ofJet c (gridRatio c.q c.F c.R c.S c.N T α δ zero one)))
    (row : IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ δ zero)))
    (next : IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ δ one))) :
    IsDilation c p (ofJet c (gridRatio c.q c.F c.R c.S c.N T α δ one one)) := by
  let L := mixedSpeed c.q c.F c.R c.S one one α
  let V := coeffScalar c.q c.F c.R c.S δ
  have fact := mixed_ratio_special c X T α δ pair ht hn hα sqα
  rw [mixed_ratio_right_zero α δ δ ht hn] at row
  refine IsDilation.of_doubled_pow ?_ (ht.grid_ratio α δ one one hn) hq hp hk hn odd hδ
  have unit := (ht.mixed_ratio α δ δ one hn).mul
    ((ht.grid_ratio α δ zero one hn).rescale L hn) hn
  refine IsDilation.of_mul ?_ (next.mul (base.rescale L)) unit
  rw [of_jet_mul, ← rescale_jet, fact, sq, sq]
  exact ((base.mul base).mul (row.mul row)).mul
    ((IsDilation.one c p).sub ((dx.rescale α).mul (dx.rescale V)))

theorem grid_ratio_dilation (p T α δ l m : PTm n)
    (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N)
    (base : IsDilation c p (ofJet c (gridRatio c.q c.F c.R c.S c.N T α δ one one)))
    (step : IsDilation c p (ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ l m))) :
    IsDilation c p (ofJet c (gridRatio c.q c.F c.R c.S c.N T α δ l m)) := by
  rw [← mixed_ratio_mul α δ l m ht hn]
  exact step.mul (base.pow _)

#print axioms mixed_ratio_recovery
#print axioms grid_ratio_dilation

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
