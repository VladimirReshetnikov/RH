import IPRADerivations.Algebra.FiniteSeries.ExponentialMap
import IPRADerivations.Algebra.FiniteSeries.RootPowerBlocks
import IPRADerivations.Algebra.FiniteSeries.WordIndex
import IPRADerivations.Algebra.FiniteSeries.RetractProduct

/-! # Evaluate the full source series in a coefficient extension

The input B can be computed by summing in the larger algebra.
Only its total is compared with the exponent A. Use the image
of the base parameter even when it differs from the generator
of the extension. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def extendedSource (p d L J r s X P B : PTm n) :=
  let q := pw p (d+d)
  let N := wordLength d L
  jetMul q J r s N P (jetExponential p (d+d) J r s X d N B (quo d two))

theorem source_congr (p d D R S X N W A B : PTm n)
    (eq : Γ ⊢[PRAAx] A ≐ B) :
    let J := fun Y => jetMul (pw p (d+d)) D R S N W (jetExponential p (d+d) D R S X d N Y (quo d two))
    Γ ⊢[PRAAx] J A ≐ J B := by
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  ipra_rw [eq] using [subst_jetExponential]

theorem jet_map_source [ModularCoefficients] (f : PTm 2) (p d L D R S J r s x X W A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p (d+d)))
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p (d+d)) D R S (pw p (d+d)) J r s x)
    (sum : Γ ⊢[PRAAx] jetMap f (wordLength d L) x A ≐ B) :
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x (extendedSource p d L D R S X W A) ≐
      extendedSource p d L J r s (inst2 f X x) (jetMap f (wordLength d L) x W) B := by
  refine (jet_map_mul f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_map_exponential f _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hom).eqTrans ?_
  ipra_rw [sum] using [subst_jetExponential]

theorem map_degree_factor (f : PTm 2) (q F R S J r s x X V D d : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x) :
    Γ ⊢[PRAAx] inst2 f (degreeFactor q F R S X V D d) x ≐
      degreeFactor q J r s (inst2 f X x) (inst2 f V x) D d :=
  (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (mul_pair_congr _ _ _ _ (coeff_map_power f _ _ _ _ _ _ _ _ _ X _ hom)
      (coeff_map_power f _ _ _ _ _ _ _ _ _ V d hom))

/-- Recover the normalized coefficient at any live address. The
ramification degree e can differ from both coefficient widths. -/
theorem retract_source_at [ModularCoefficients] (f g : PTm 2)
    (p d L D R S J r s x y X V e W A B i : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p (d+d)))
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p (d+d)) D R S (pw p (d+d)) J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g (pw p (d+d)) D x y)
    (sum : Γ ⊢[PRAAx] jetMap f (wordLength d L) x A ≐ B)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p (d+d)
    let Y := extendedSource p d L D R S X W A
    let T := extendedSource p d L J r s (inst2 f X x) (jetMap f (wordLength d L) x W) B
    let C := degreeFactor q J r s (inst2 f X x) (inst2 f V x) e d
    Γ ⊢[PRAAx] inst2 g (coeffMul q J r s C (entry T i)) y ≐
      coeffMul q D R S (degreeFactor q D R S X V e d) (entry Y i) := by
  intro q Y T C
  have h := map_degree_factor f q D R S J r s x X V e d hom
  have t := jet_map_source f p d L D R S J r s x X W A B hq hom sum
  exact retract_product_at f g q D R S J r s x y _ _ Y C T i hq hom ret h t hi

#print axioms retract_source_at
#print axioms source_congr
#print axioms jet_map_source
#print axioms map_degree_factor

end LeanProofs.IPRA.Algebra.FiniteSeries
