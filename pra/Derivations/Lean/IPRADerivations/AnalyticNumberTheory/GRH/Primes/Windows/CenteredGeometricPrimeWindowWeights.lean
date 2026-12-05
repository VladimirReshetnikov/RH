import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeWindowGrowth
import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightFacts

/-! Choose the original outer coefficients on the two exact source
denominators, and read the resulting physical tolerance at the
selected row. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeWindowWeights

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeModelGuard (common_positive totient_positive)
open CenteredGeometricPrimeMoment (Data common)
open CenteredGeometricPrimeWindowGrowth (sourceGrowth source_growth_at subst_sourceDenominator)
open GaussianRationalHorner (positive_product)
open SignedGammaMomentBudget (order)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- When the underlying cutoffs and arithmetic factorial agree, the
two original denominator factors differ only by their totients. -/
theorem source_denominator_le_of_common_factors (f g : Data) (x : PTm n)
    (hf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (hCommon : Γ ⊢[PRAAx] common g x ≐ common f x)
    (hFact : Γ ⊢[PRAAx] fact (scalarAt g.arithmetic.horizon x) ≐ fact (scalarAt f.arithmetic.horizon x)) :
    Γ ⊢[PRAAx] le (sourceDenominator g x) (scalarAt g.arithmetic.modulus x*sourceDenominator f x) := by
  let q := scalarAt g.arithmetic.modulus x
  let p := phi (scalarAt f.arithmetic.modulus x)
  let B := common f x
  let F := fact (scalarAt f.arithmetic.horizon x)
  have hd : Γ ⊢[PRAAx] le (phi q) q := LeanProofs.IPRA.AnalyticNumberTheory.SieveWeightFacts.phi_le (Common.pos_of_one_le hg)
  have paid : Γ ⊢[PRAAx] le (phi q) (q*p) :=
    le_trans hd (le_congr (Common.mul_one_right q) (.eqRefl _) (mul_le_mul_left q (totient_positive _ hf)))
  have read : Γ ⊢[PRAAx] sourceDenominator g x ≐ B*phi q*F :=
    congrMul (congrMul hCommon (.eqRefl (phi q))) hFact
  have goal : Γ ⊢[PRAAx] B*(q*p)*F ≐ q*(B*p*F) := by ipra_ring
  exact le_congr read.eqSymm goal (mul_le_mul_right F (mul_le_mul_left B paid))

/-- One extra power of the original scale pays the ratio between the
shared source clearing and the principal source denominator. -/
theorem source_scale_le_of_modulus (f g : Data) (x a : PTm n)
    (hf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (hCommon : Γ ⊢[PRAAx] common g x ≐ common f x)
    (hFact : Γ ⊢[PRAAx] fact (scalarAt g.arithmetic.horizon x) ≐ fact (scalarAt f.arithmetic.horizon x))
    (hLarge : Γ ⊢[PRAAx] le (succ (scalarAt g.arithmetic.modulus x)) a) :
    Γ ⊢[PRAAx] le (sourceDenominator f x+sourceDenominator g x) (a*sourceDenominator f x) := by
  let Z := sourceDenominator f x
  let q := scalarAt g.arithmetic.modulus x
  have cap := source_denominator_le_of_common_factors f g x hf hg hCommon hFact
  have paid : Γ ⊢[PRAAx] le (Z+sourceDenominator g x) (succ q*Z) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left Z cap)
  exact le_trans paid (mul_le_mul_right Z hLarge)

/-- The exact cross weights preserve the target normalized mixture
u·f−c·g at both original source denominators. -/
def withPhysicalWeights (grid : Grid) (f g : Data) (b u c : PTm 1) : Grid :=
  let X := pw grid.scale (succ b)
  let P := sourceDenominator f (var 0)
  let Q := sourceDenominator g (var 0)
  { grid with
    order := order (succ b)
    multiplier := u*Q*X
    place := c*P*X
    tolerance := u*Q*grid.denominator*sourceGrowth f g }

theorem physical_weight_parameters (grid : Grid) (f g : Data) (b u c : PTm 1) (x : PTm n) :
    let w := withPhysicalWeights grid f g b u c
    let d := scalarAt b x
    let a := scalarAt grid.scale x
    let S := scalarAt grid.denominator x
    let Zf := sourceDenominator f x
    let Zg := sourceDenominator g x
    let u0 := scalarAt u x
    let c0 := scalarAt c x
    scalarAt w.order x = order (succ d) ∧
      scalarAt w.multiplier x = u0*Zg*pw a (succ d) ∧
      scalarAt w.place x = c0*Zf*pw a (succ d) ∧
      scalarAt w.tolerance x = u0*Zg*S*(Zf+Zg) := by
  intro w d a S Zf Zg u0 c0
  have sum : Syn.subst (fun _ => x) (sourceGrowth f g) = Zf+Zg := source_growth_at f g x
  simp only [w, withPhysicalWeights, order, scalarAt, pw, PTm.subst_num, PTm.subst_succ, PTm.subst_mul,
    PTm.subst_add, subst_ap2, subst_sourceDenominator, Syn.subst_var, sum, d, a, S, Zf, Zg, u0, c0]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- The physical coefficients pay the exact original window tolerance
identity, with the extra exponent used to absorb the source ratio. -/
theorem physical_weight_tolerance (grid : Grid) (f g : Data) (b u c : PTm 1) (x : PTm n) :
    let w := withPhysicalWeights grid f g b u c
    let a := scalarAt w.scale x
    let S := scalarAt w.denominator x
    let Z := sourceDenominator f x+sourceDenominator g x
    Γ ⊢[PRAAx] scalarAt w.multiplier x*(S*Z) ≐ scalarAt w.tolerance x*pw a (succ (scalarAt b x)) := by
  intro w a S Z
  have p := physical_weight_parameters grid f g b u c x
  change Γ ⊢[PRAAx] scalarAt (withPhysicalWeights grid f g b u c).multiplier x*(S*Z) ≐
    scalarAt (withPhysicalWeights grid f g b u c).tolerance x*pw a (succ (scalarAt b x))
  rw [p.2.1, p.2.2.2]
  change Γ ⊢[PRAAx]
    (scalarAt u x*sourceDenominator g x*pw a (succ (scalarAt b x)))*(S*Z) ≐
      (scalarAt u x*sourceDenominator g x*S*Z)*pw a (succ (scalarAt b x))
  ipra_ring

/-- The configured exact weights satisfy the positivity, order, and
place bounds once the normalized weights satisfy the place inequality. -/
theorem physical_weight_guards (grid : Grid) (f g : Data) (b u c : PTm 1) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hu : Γ ⊢[PRAAx] le one (scalarAt u x))
    (hqf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hqg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (hCommon : Γ ⊢[PRAAx] common g x ≐ common f x)
    (hFact : Γ ⊢[PRAAx] fact (scalarAt g.arithmetic.horizon x) ≐ fact (scalarAt f.arithmetic.horizon x))
    (place : Γ ⊢[PRAAx] le (scalarAt c x*scalarAt f.arithmetic.modulus x)
      (scalarAt u x*pw (scalarAt grid.scale x) (num 12))) :
    let w := withPhysicalWeights grid f g b u c
    Γ ⊢[PRAAx] le one (scalarAt w.multiplier x) ⋏
      (scalarAt w.order x ≐ order (succ (scalarAt b x))) ⋏
      le (scalarAt w.place x) (scalarAt w.multiplier x*pw (scalarAt w.scale x) (num 12)) := by
  intro w
  let a := scalarAt grid.scale x
  let P := pw a (succ (scalarAt b x))
  let u0 := scalarAt u x
  let c0 := scalarAt c x
  let q := scalarAt f.arithmetic.modulus x
  let Zf := sourceDenominator f x
  let Zg := sourceDenominator g x
  let A := pw a (num 12)
  have hZg : Γ ⊢[PRAAx] le one Zg := positive_product _ _
    (positive_product _ _ (common_positive g x) (totient_positive _ hqg))
    (GammaEulerMesh.factorial_positive _)
  have pos : Γ ⊢[PRAAx] le one (u0*Zg*P) :=
    positive_product _ _ (positive_product _ _ hu hZg) (pw_one_le ha _)
  have den := source_denominator_le_of_common_factors g f x hqg hqf hCommon.eqSymm hFact.eqSymm
  have first := mul_le_mul_right P (mul_le_mul_left c0 den)
  have second := mul_le_mul_right (Zg*P) place
  have rearranged : Γ ⊢[PRAAx] le (c0*Zf*P) ((u0*Zg*P)*A) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) first) (le_congr (.eqRefl _) (by ipra_ring) second)
  change Γ ⊢[PRAAx] le one (scalarAt (withPhysicalWeights grid f g b u c).multiplier x) ⋏
    (scalarAt (withPhysicalWeights grid f g b u c).order x ≐ order (succ (scalarAt b x))) ⋏
    le (scalarAt (withPhysicalWeights grid f g b u c).place x)
      (scalarAt (withPhysicalWeights grid f g b u c).multiplier x*A)
  have fields := physical_weight_parameters grid f g b u c x
  rw [fields.1, fields.2.1, fields.2.2.1]
  exact .andI pos (.andI (.eqRefl _) rearranged)

/-- Read the S-cleared selected row as the original source comparison
at physical tolerance 1/a^b. The final integer multiplier on the
tolerance is the exact common clearing of the normalized comparison. -/
theorem physical_tolerance_of_selected_row (p m v w S a b u c Zf Zg : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (ha : Γ ⊢[PRAAx] le one a)
    (hScale : Γ ⊢[PRAAx] le (Zf+Zg) (a*Zf)) :
    let U := u*Zg*pw a (succ b)
    let C := c*Zf*pw a (succ b)
    let E := u*Zg*S*(Zf+Zg)
    (Γ ⊢[PRAAx] le (U*(S*p)+C*(S*w)) (U*(S*m)+C*(S*v)+E)) →
    (Γ ⊢[PRAAx] le (pw a b*(u*Zg*p+c*Zf*w))
      (pw a b*(u*Zg*m+c*Zf*v)+u*Zg*Zf)) := by
  intro U C E row
  let D := a*S
  let P := pw a b
  let T := u*Zg*Zf
  have read (r s : PTm n) : Γ ⊢[PRAAx] U*(S*r)+C*(S*s) ≐ D*(P*(u*Zg*r+c*Zf*s)) :=
    (congrAdd (congrMul (congrMul (.eqRefl (u*Zg)) (pw_succ a b)) (.eqRefl (S*r)))
      (congrMul (congrMul (.eqRefl (c*Zf)) (pw_succ a b)) (.eqRefl (S*s)))).eqTrans
      (by dsimp only [D,P]; ipra_ring)
  have pay : Γ ⊢[PRAAx] le E (D*T) :=
    le_congr (.eqRefl _) (by dsimp only [D,T]; ipra_ring) (mul_le_mul_left (u*Zg*S) hScale)
  have total := le_trans row (add_le_add_left (U*(S*m)+C*(S*v)) pay)
  exact Common.mul_cancel_le (positive_product _ _ ha hS)
    (le_congr (read p w) ((congrAdd (read m v) (.eqRefl _)).eqTrans (mul_add D _ _).eqSymm) total)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeWindowWeights
