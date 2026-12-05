import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourResidueCharacterMass

/-! Sum the actual four supported character rows in each complete
Dirichlet period, retaining their sampled Gaussian coefficients. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResiduePrefix
open_ipra
open LeanProofs.IPRA.Analysis
open SmallModulusRealAxisMass (mass mass_zero mass_succ subst_mass)
open FourResidueCharacterMass (value)
open FourResidueAxisMargin (weighted)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_represents)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (qadd qmul qzero ofGaussian_canonical canonical_unique zero_represents)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qzero_add qzero_canonical)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum sum_index_congr add_shuffle)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GeneratedExponentTables (count subst_count)
open ChangedLevelCharacterSamples (sample subst_sample)
open ChangedLevelPrimePrefix (prefixData subst_prefixData)
open CorrectedCharacterWeightedTail (body)
open RawCharacterPrunedSampling (shortPrefix)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def row (M K a b q h y o c : PTm n) :=
  let w (r : PTm n) := rootWeight K a b (M*q+r)
  let z := sample q o c
  weighted (w one) (w (one+h)) (w y) (w (y+h)) (unit K) (z (one+h)) (z y) (z (y+h))

/-- A complete period read directly from the original weighted row program. -/
def periodLaw (q h y : ℕ) : Prop := ∀ {k : ℕ} {Δ : List (Fm PTm k)}
    (M o c K p a b tp tn den : PTm k), (Δ ⊢[PRAAx] lt o (count (num q))) →
    (Δ ⊢[PRAAx] le one den) → (Δ ⊢[PRAAx] tp ≐ tn) →
    let head (N : PTm k) := shortPrefix N (num q) o c K p a b tp tn den
    Δ ⊢[PRAAx] head (succ M*num q) ≐ qadd (head (M*num q)) (row M K a b (num q) (num h) (num y) o c)

private theorem step (M K a b q h y o c : PTm n) :
    Γ ⊢[PRAAx] qadd (value M K a b q h y o c) (row M K a b q h y o c) ≐ value (succ M) K a b q h y o c := by
  let D := unit K
  let z := sample q o c
  let A (r : PTm n) := radiusPoint (mass M K a b q r) D
  let B (r : PTm n) := radiusPoint (rootWeight K a b (M*q+r)) D
  let C (r : PTm n) := radiusPoint (mass (succ M) K a b q r) D
  have add (r : PTm n) : Γ ⊢[PRAAx] qadd (A r) (B r) ≐ C r :=
    (radius_add_same _ _ _ (unit_positive K)).eqTrans (radius_congr (mass_succ M K a b q r).eqSymm (.eqRefl _))
  have coefficient (r : PTm n) : Γ ⊢[PRAAx] qadd (qmul (z r) (A r)) (qmul (z r) (B r)) ≐ qmul (z r) (C r) :=
    (qmul_add _ _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) (add r))
  let r := one+h
  let t := y+h
  have first := (add_shuffle (A one) (qmul (z r) (A r)) (B one) (qmul (z r) (B r))).eqTrans
    (qadd_congr (add one) (coefficient r))
  have mid := (add_shuffle _ (qmul (z y) (A y)) _ (qmul (z y) (B y))).eqTrans (qadd_congr first (coefficient y))
  exact (add_shuffle _ (qmul (z t) (A t)) _ (qmul (z t) (B t))).eqTrans (qadd_congr mid (coefficient t))

private def law (q h y : ℕ) (M o c K p a b tp tn den : PTm n) :=
  sum body (M*num q) (prefixData (num q) o c K p a b tp tn den) ≐ value M K a b (num q) (num h) (num y) o c

ipra_subst law [value,weighted,GaussianRationalFiniteSum.subst_sum,subst_prefixData,
  GaussianRationalHorner.subst_qadd,GaussianRationalHorner.subst_qmul,GaussianDominantPairAlgebra.subst_radiusPoint,
  subst_sample,subst_mass,subst_unit,PTm.subst_mul,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem start (q h y : ℕ) (o c K p a b tp tn den : PTm n) : Γ ⊢[PRAAx] law q h y zero o c K p a b tp tn den := by
  let Q : PTm n := num q
  let x := prefixData Q o c K p a b tp tn den
  let D := unit K
  let z := sample Q o c
  have hd := unit_positive (Γ := Γ) K
  have zz : Γ ⊢[PRAAx] radiusPoint zero D ≐ qzero :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hd) qzero_canonical hd (radius_represents zero D hd) (zero_represents _)
  have empty (r : PTm n) : Γ ⊢[PRAAx] radiusPoint (mass zero K a b Q r) D ≐ qzero :=
    (radius_congr (mass_zero K a b Q r) (.eqRefl D)).eqTrans zz
  have other (r : PTm n) := (qmul_congr (.eqRefl (z r)) (empty r)).eqTrans (qmul_zero_right _)
  have both {v w : PTm n} (hv : Γ ⊢[PRAAx] v ≐ qzero) (hw : Γ ⊢[PRAAx] w ≐ qzero) :=
    (qadd_congr hv hw).eqTrans (qzero_add qzero qzero_canonical)
  have result := both (both (both (empty one) (other (one+num h))) (other (num y))) (other (num y+num h))
  exact (sum_index_congr body (zero_mul Q) (.eqRefl x)).eqTrans ((GaussianRationalFiniteSum.sum_zero body x).eqTrans result.eqSymm)

theorem prefix_eq (q h y : ℕ) (period : periodLaw q h y) (M o c K p a b tp tn den : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (count (num q))) (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] shortPrefix (M*num q) (num q) o c K p a b tp tn den ≐ value M K a b (num q) (num h) (num y) o c := by
  let up (x : PTm n) := Syn.shift x
  have all : Γ ⊢[PRAAx] .all (law q h y (var 0) (up o) (up c) (up K) (up p) (up a) (up b) (up tp) (up tn) (up den)) := by
    ipra_qfind [up,subst_law]
    · exact start q h y o c K p a b tp tn den
    · have ok : Γ.map Fm.shift ⊢[PRAAx] lt (up o) (count (num q)) := by
        simpa only [up,Syn.shift,subst_count,PTm.subst_num] using Order.shift_lt ho
      let Δ := law q h y (var 0) (up o) (up c) (up K) (up p) (up a) (up b) (up tp) (up tn) (up den) :: Γ.map Fm.shift
      have next := period (Δ := Δ) (var 0) (up o) (up c) (up K) (up p) (up a) (up b) (up tp) (up tn) (up den)
        ok.wk (Order.shift_one_le hd).wk height.shift.wk
      exact next.eqTrans ((qadd_congr Prf.hyp0 (.eqRefl _)).eqTrans (step _ _ _ _ _ _ _ _ _))
  change Γ ⊢[PRAAx] law q h y M o c K p a b tp tn den
  simpa only [up,subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE M

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResiduePrefix
