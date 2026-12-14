import IPRADerivations.Algebra.DividedPowers.OrdinaryRatio
import IPRADerivations.Algebra.DividedPowers.OrdinaryWeightPair
import IPRADerivations.Algebra.DividedPowers.OrdinaryThetaPair
import IPRADerivations.Algebra.FiniteSeries.MixedSpeedInitial

/-! # Correct a theta ratio at a pair of speeds

For a speed l + mα remove the norm power of T and the lm-th
power of the ratio at 1 + α. Both exponents satisfy the same
parallelogram identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def gridRatio (q F R S N T α δ l m : PTm n) :=
  thetaRatio q F R S N T (mixedSpeed q F R S l m α) (mixedNorm δ l m)
omit [Coefficients] in
ipra_subst gridRatio [subst_thetaRatio,subst_mixedSpeed,subst_mixedNorm]

def mixedRatio (q F R S N T α δ l m : PTm n) :=
  let H := gridRatio q F R S N T α δ
  weightRatio q F R S N (H l m) (H one one) (mixedTerm l m)
omit [Coefficients] in
ipra_subst mixedRatio [subst_gridRatio,subst_weightRatio,subst_mixedTerm]

variable {c : TableContext Γ} {T : PTm n}

theorem Principal.grid_ratio (ht : Principal c T) (α δ l m : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N) :
    Principal c (gridRatio c.q c.F c.R c.S c.N T α δ l m) :=
  ht.theta_ratio _ _ hn

theorem Principal.mixed_ratio (ht : Principal c T) (α δ l m : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N) :
    Principal c (mixedRatio c.q c.F c.R c.S c.N T α δ l m) :=
  (ht.grid_ratio α δ l m hn).weight_ratio (ht.grid_ratio α δ one one hn) _ hn

variable [ModularCoefficients]

theorem mixed_ratio_mul (α δ l m : PTm n) (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N) :
    let H := gridRatio c.q c.F c.R c.S c.N T α δ
    let U := mixedRatio c.q c.F c.R c.S c.N T α δ
    ofJet c (U l m) * jetPow c (ofJet c (H one one)) (mixedTerm l m) = ofJet c (H l m) :=
  weight_ratio_mul _ _ (ht.grid_ratio α δ one one hn)

theorem mixed_ratio_pair (c : TableContext Γ) (X T α δ r s a b u v l m i j : PTm n)
    (pair : ThetaPair c X T r s)
    (plus : Γ ⊢[PRAAx] coeffAdd c.q c.F r s ≐ mixedSpeed c.q c.F c.R c.S a b α)
    (minus : Γ ⊢[PRAAx] coeffAdd c.q c.F r (coeffScale c.q c.F (pred c.q) s) ≐
      mixedSpeed c.q c.F c.R c.S u v α)
    (hr : Γ ⊢[PRAAx] r ≐ mixedSpeed c.q c.F c.R c.S l m α)
    (hs : Γ ⊢[PRAAx] s ≐ mixedSpeed c.q c.F c.R c.S i j α)
    (norm : let k := mixedNorm δ
      Γ ⊢[PRAAx] k a b + k u v ≐ k l m + k l m + k i j + k i j)
    (cross : let k := mixedTerm
      Γ ⊢[PRAAx] k a b + k u v ≐ k l m + k l m + k i j + k i j) :
    let U x y := ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ x y)
    let D z := jetRescaleHom c z (ofJet c X)
    U a b * U u v = U l m ^ 2 * U i j ^ 2 * (1 - D r * D s) := by
  let f z := ofJet c (jetRescale c.q c.F c.R c.S c.N z T)
  have eq {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) : f x = f y :=
    of_jet_congr c (jet_rescale_congr _ _ _ _ _ e (.eqRefl _))
  unfold ThetaPair at pair
  dsimp only at pair
  dsimp only [f] at eq
  rw [eq plus, eq minus, eq hr, eq hs] at pair
  let inv A := ofJet c (jetPower c.q c.F c.R c.S c.N A (pred (pw c.q c.N)))
  let C := gridRatio c.q c.F c.R c.S c.N T α δ one one
  have first := jet_pair_correct c pair (inv T) _ _ _ _ norm
  exact jet_pair_correct c first (inv C) _ _ _ _ cross

#print axioms Principal.grid_ratio
#print axioms Principal.mixed_ratio
#print axioms mixed_ratio_mul
#print axioms mixed_ratio_pair

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
