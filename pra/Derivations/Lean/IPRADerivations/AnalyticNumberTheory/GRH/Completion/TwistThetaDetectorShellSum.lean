import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelMass
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity
import IPRADerivations.Core.SpecializeTactic

/-! A uniform first-moment estimate on a detector shell pays exactly its
harmonic mass. This applies to the actual clipped block of panel indices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorShellSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianRationalFiniteProduct (offset_at)
open RationalArithmetic (multiply multiply_monotone)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalAlgebra (multiply_commutative multiply_congr positive_product)
open RationalSumLinearity (scaledBody scaledSum scaled_term sum_homogeneous)
open RationalFiniteSum (sum term termwiseLE sum_monotone)
open RationalNonnegativePowers (fraction_multiply)
open TwistThetaDyadicQuadrature (shellMass)
open TwistThetaDetectorGrid (clippedMass clipped_mass_le harmonicScale gridEnd)
open TwistThetaDetectorShellPanels (offset shellPanels)
open TwistThetaDetectorPanelMass (harmonicBody harmonicData harmonic_at harmonic_shell_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Detector time-row value multiplied by the exact harmonic weight. -/
def weightedPanelBody (r : PTm 2) : PTm 2 :=
  multiply (fraction one (fstT (var 1)+var 0)) (inst2 r (var 0) (sndT (var 1)))

theorem weighted_panel_at (r : PTm 2) (K i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedPanelBody r) i (pairT K x) ≐ multiply (fraction one (K+i)) (inst2 r i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT K x] (weightedPanelBody r) ≐ _
  simp only [weightedPanelBody, RationalArithmetic.subst_multiply, GaussianEuclideanDistanceName.subst_fraction,
    PTm.subst_add, subst_fstT, subst_sndT, subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (multiply (fraction one (var 0+var 1)) (inst2 r (var 1) (var 2)) : PTm 3)
    with [fst_pair K x, .eqRefl i, snd_pair K x]

def shellContribution (r : PTm 2) (K T k g x : PTm n) : PTm n :=
  sum (offB (weightedPanelBody r)) (shellPanels K T k g) (pairT (offset K T k g) (pairT K x))

/-- A rational bound on every first-moment observation in this shell. -/
def rowBounds (r : PTm 2) (K T k g x R : PTm n) : Fm PTm n := .all
  (lt (var 0) (shellPanels (Syn.shift K) (Syn.shift T) (Syn.shift k) (Syn.shift g)) ⟶
    rationalLE (inst2 r (offset (Syn.shift K) (Syn.shift T) (Syn.shift k) (Syn.shift g)+var 0) (Syn.shift x)) (Syn.shift R))

ipra_subst shellContribution
ipra_subst rowBounds [Syn.subst_shift, Syn.shift_subst]

private theorem row_bound_at (r : PTm 2) (K T k g x R i : PTm n)
    (h : Γ ⊢[PRAAx] rowBounds r K T k g x R)
    (hi : Γ ⊢[PRAAx] lt i (shellPanels K T k g)) :
    Γ ⊢[PRAAx] rationalLE (inst2 r (offset K T k g+i) x) R := by
  ipra_specialize h at i as bound with [hi]
  exact bound

private theorem weighted_row_bound (r : PTm 2) (K T k g x R i : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] rowBounds r K T k g x R)
    (hi : Γ ⊢[PRAAx] lt i (shellPanels K T k g)) :
    Γ ⊢[PRAAx] rationalLE
      (inst2 (offB (weightedPanelBody r)) i (pairT (offset K T k g) (pairT K x)))
      (inst2 (scaledBody harmonicBody) i (pairT R (harmonicData K T k g))) := by
  let a := offset K T k g
  let w := fraction one (K+(a+i))
  have source := (offset_at (Γ := Γ) (weightedPanelBody r) a i (pairT K x)).eqTrans (weighted_panel_at r K (a+i) x)
  have hD : Γ ⊢[PRAAx] le one (K+(a+i)) := by ipra_pos with [hK]
  have nonnegative := GaussianRationalL1.nonnegative_of_representation w one _ hD (fraction_represents _ _ hD)
  have cmp := multiply_monotone w _ R nonnegative (row_bound_at r K T k g x R i h hi)
  have target := (scaled_term harmonicBody i R (harmonicData K T k g)).eqTrans
    ((multiply_congr (.eqRefl R) (harmonic_at K T k g i hK hT hi)).eqTrans (multiply_commutative R w))
  exact rationalLE_congr source.eqSymm target.eqSymm cmp

/-- Summing a uniform first-moment radius over the shell uses its uncut
harmonic mass as the upper budget. -/
theorem shell_contribution_le (r : PTm 2) (K T k g x A B : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] rowBounds r K T k g x (fraction A B)) :
    let F := harmonicScale K T
    Γ ⊢[PRAAx] rationalLE (shellContribution r K T k g x) (fraction (A*shellMass K k F g) (B*F)) := by
  intro F
  let L := shellPanels K T k g
  let R := fraction A B
  let src := pairT (offset K T k g) (pairT K x)
  let tgt := pairT R (harmonicData K T k g)
  have rows : Γ ⊢[PRAAx] termwiseLE (offB (weightedPanelBody r)) (scaledBody harmonicBody) L src tgt := by
    ipra_enter [hi] with [hK, hT, h] using [L, src, tgt, R]
    exact weighted_row_bound r (Syn.shift K) (Syn.shift T) (Syn.shift k) (Syn.shift g) (Syn.shift x)
      (fraction (Syn.shift A) (Syn.shift B)) (var 0) hK hT h hi
  have main := sum_monotone (offB (weightedPanelBody r)) (scaledBody harmonicBody) L src tgt rows
  have factor := (sum_homogeneous harmonicBody L R (harmonicData K T k g)).eqTrans
    (multiply_congr (.eqRefl R) (harmonic_shell_sum K T k g hK hT))
  have hF : Γ ⊢[PRAAx] le one F :=
    Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Primes.fact_pos (gridEnd K T))
  have natMass := clipped_mass_le (Γ := Γ) K T k F g
  have mass : Γ ⊢[PRAAx] rationalLE (fraction (clippedMass K T k F g) F) (fraction (shellMass K k F g) F) :=
    fraction_order _ _ _ _ hF hF (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left F natMass))
  have nonnegative := GaussianRationalL1.nonnegative_of_representation R A B hB (fraction_represents A B hB)
  have upper := multiply_monotone R _ _ nonnegative mass
  exact rationalLE_congr (.eqRefl _) (fraction_multiply _ _ _ _ hB hF)
    (transitive (rationalLE_congr (.eqRefl _) factor main) upper)

#print axioms shell_contribution_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorShellSum
