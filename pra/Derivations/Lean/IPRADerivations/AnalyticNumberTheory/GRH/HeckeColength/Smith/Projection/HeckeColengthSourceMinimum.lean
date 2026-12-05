import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthCappedValuation
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthNormalizedColumn
import IPRADerivations.Foundations.ApproximateWitness

/-!
# Choose a minimum valuation in the actual source coordinates

Flatten the live rectangle by row and choose an index attaining
the minimum capped valuation. A nonzero source coordinate forces
the selected valuation below the cap.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSourceMinimum

open_ipra exports
open LeanProofs.IPRA.Foundations.ApproximateWitness (argmin argmin_spec argmin_minimal subst_argmin)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr add_lt_left)
open HeckeColengthCappedValuation
  (cappedValuation subst_cappedValuation capped_valuation_le capped_valuation_divisible
    capped_valuation_next_fails capped_valuation_lt_of_nonzero)
open HeckeColengthNormalizedColumn
  (divisibleResidueRow subst_divisibleResidueRow divisibleSourceColumn normalizedSourceColumn normalized_source_coordinate_nonzero)

set_option autoImplicit false
set_option maxHeartbeats 610000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def coeff (D Z r : PTm k) : PTm k :=
  entry (entry Z (quo r D)) (rem r D)

ipra_subst coeff [subst_ap2, subst_entry]

private def scoreData (p H D Z : PTm k) : PTm k := pairVector 3 ![p,H,D,Z]
ipra_subst scoreData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 4) : PTm k := pairVectorField 3 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 4) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 3 x i

private theorem field_at (p H D Z : PTm k) (i : Fin 4) :
    Γ ⊢[PRAAx] field (scoreData p H D Z) i ≐ ![p,H,D,Z] i :=
  pairVectorField_eq 3 ![p,H,D,Z] (.eqRefl _) i

private def scoreBody : PTm 2 :=
  let x := var 1
  cappedValuation (field x 0) (field x 1) (coeff (field x 2) (field x 3) (var 0))

private theorem score_at (p H D Z r : PTm k) :
    Γ ⊢[PRAAx] inst2 scoreBody r (scoreData p H D Z) ≐ cappedValuation p H (coeff D Z r) := by
  simp only [scoreBody, inst2, subst_cappedValuation, subst_coeff, subst_field,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (cappedValuation (var 0) (var 1) (coeff (var 2) (var 3) (var 4)) : PTm 5)
    with [field_at p H D Z 0, field_at p H D Z 1, field_at p H D Z 2, field_at p H D Z 3, .eqRefl r]

/-- The position of a least-valuation live source coefficient. -/
def minimumValuationPosition (p H D Z n : PTm k) : PTm k :=
  argmin scoreBody (pred (D*n)) (scoreData p H D Z)

ipra_subst minimumValuationPosition [subst_argmin, subst_scoreData, PTm.subst_mul, PTm.subst_pred]

/-- The valuation of that exact source coefficient. -/
def minimumValuation (p H D Z n : PTm k) : PTm k :=
  cappedValuation p H (coeff D Z (minimumValuationPosition p H D Z n))

ipra_subst minimumValuation [subst_cappedValuation, subst_coeff, subst_minimumValuationPosition]

private theorem positive_area (D n : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] D*n ≐ succ (pred (D*n)) :=
  Common.pos_of_one_le (le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hD hn))

/-- The minimizing coordinate is inside the actual source rectangle. -/
theorem minimum_valuation_position_live (p H D Z n : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one n) :
    let r := minimumValuationPosition p H D Z n
    Γ ⊢[PRAAx] lt (quo r D) n ⋏ lt (rem r D) D := by
  intro r
  have live := lt_congr (.eqRefl r) (positive_area D n hD hn).eqSymm
    (Order.lt_succ_of_le (argmin_spec scoreBody (pred (D*n)) (scoreData p H D Z)).andE₁)
  exact .andI (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hD) live) (rem_lt r D hD)

/-- Every live source coefficient has valuation at least the
computed minimum. -/
theorem minimum_valuation_le_at (p H D Z n i l : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] lt i n) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] le (minimumValuation p H D Z n) (cappedValuation p H (entry (entry Z i) l)) := by
  let r := minimumValuationPosition p H D Z n
  let s := D*i+l
  have packed := divide_unique D s i l hD (.eqRefl s) hl
  have read : Γ ⊢[PRAAx] coeff D Z s ≐ entry (entry Z i) l :=
    entry_congr (entry_congr (.eqRefl Z) packed.andE₁) packed.andE₂
  have corner : Γ ⊢[PRAAx] lt s (D*succ i) :=
    lt_congr (.eqRefl s) (mul_succ D i).eqSymm (add_lt_left (D*i) hl)
  have live := lt_of_lt_of_le corner (mul_le_mul_left D hi)
  have live' := Order.le_of_lt_succ (lt_congr (.eqRefl s) (positive_area D n hD hn) live)
  have atScore : Γ ⊢[PRAAx] inst2 scoreBody s (scoreData p H D Z) ≐ cappedValuation p H (entry (entry Z i) l) :=
    (score_at p H D Z s).eqTrans (by
      ipra_congr (cappedValuation (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl p, .eqRefl H, read])
  exact le_congr (score_at p H D Z r) atScore (argmin_minimal scoreBody live')

/-- The prime power at the selected minimum is a common divisor of
the entire source, when its live entries are reduced residues. -/
theorem minimum_valuation_divides_source (p H q D Z n : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one n)
    (reduced : Γ ⊢[PRAAx] divisibleSourceColumn q D one Z n) :
    Γ ⊢[PRAAx] divisibleSourceColumn q D (pw p (minimumValuation p H D Z n)) Z n := by
  ipra_enter [hi, hl] with [hD, hn, reduced]
  refine .andI (HeckeColengthNormalizedColumn.divisible_residue_row_at _ _ one _ (var 0) ?_ hl).andE₁
    (capped_valuation_divisible _ _ _ _ (minimum_valuation_le_at _ _ _ _ _ (var 1) (var 0) hD hn hi hl))
  ipra_elim reduced at (var 1) with [hi] using [divisibleSourceColumn]

/-- Below the precision cap, the selected normalized row has a
live coordinate nonzero modulo the prime. -/
theorem minimum_normalized_coordinate_nonzero_below_cap (p H D Z n : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one n)
    (below : Γ ⊢[PRAAx] lt (minimumValuation p H D Z n) H) :
    let r := minimumValuationPosition p H D Z n
    let e := minimumValuation p H D Z n
    let V := normalizedSourceColumn (pw p e) D Z n
    Γ ⊢[PRAAx] neg (rem (entry (entry V (quo r D)) (rem r D)) p ≐ zero) := by
  intro r e V
  let x := coeff D Z r
  have live := minimum_valuation_position_live p H D Z n hD hn
  have factor : Γ ⊢[PRAAx] rem x (pw p e) ≐ zero := capped_valuation_divisible p H x e (le_refl e)
  have next := capped_valuation_next_fails p H x below
  have next' : Γ ⊢[PRAAx] neg (rem x (p*pw p e) ≐ zero) := by
    refine .impI (next.wk.impE ?_)
    exact (congrAp2 remF (.eqRefl x) ((pw_succ p e).eqTrans (mul_comm _ _))).eqTrans Prf.hyp0
  exact normalized_source_coordinate_nonzero p (pw p e) D Z n (quo r D) (rem r D) hp
    (pw_one_le hp e) live.andE₁ live.andE₂ factor next'

/-- As soon as some source entry is nonzero, the selected
normalized row has a live coordinate nonzero modulo the prime. -/
theorem minimum_normalized_coordinate_nonzero (p H D Z n i l : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] lt i n) (hl : Γ ⊢[PRAAx] lt l D)
    (red : Γ ⊢[PRAAx] lt (entry (entry Z i) l) (pw p H))
    (nonzero : Γ ⊢[PRAAx] neg (entry (entry Z i) l ≐ zero)) :
    let r := minimumValuationPosition p H D Z n
    let e := minimumValuation p H D Z n
    let V := normalizedSourceColumn (pw p e) D Z n
    Γ ⊢[PRAAx] neg (rem (entry (entry V (quo r D)) (rem r D)) p ≐ zero) :=
  minimum_normalized_coordinate_nonzero_below_cap p H D Z n hp hD hn
    (lt_of_le_of_lt (minimum_valuation_le_at p H D Z n i l hD hn hi hl)
      (capped_valuation_lt_of_nonzero p H (entry (entry Z i) l) hp red nonzero))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSourceMinimum
