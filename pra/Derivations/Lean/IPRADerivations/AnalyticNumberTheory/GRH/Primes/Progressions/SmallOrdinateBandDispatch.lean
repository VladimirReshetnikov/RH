import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.SmallOrdinateReport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourUnitCharacterCertificates
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallCharacterPeriods
import IPRADerivations.Foundations.BoundedSyntaxBackwardInduction

/-! Select a certified literal modulus inside the variable-modulus report.
All seven real prefixes pay the same signed ordinate band. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateBandDispatch
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open PrincipalPoleOrdinateFloor (height)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
open CountedGridResolutionTerm (resolutionT)
open RetainedReportVertexMinimum (minimumAt subst_minimumAt)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def moduli : List ℕ := [3,4,5,6,8,10,12]

private def matchesAny (q : PTm n) : List ℕ → Fm PTm n
  | [] => .bot
  | m::ms => (q ≐ num m) ⋎ matchesAny q ms

def named (q : PTm n) : Fm PTm n := matchesAny q moduli

private def outsideAt (w : ℕ) (q S H j : PTm n) : Fm PTm n := neg (named q) ⋎ lt S (unit (num w)*height j (S*H))

def outside (q S H j : PTm n) : Fm PTm n := outsideAt 94 q S H j

def outsideWide (q S H j : PTm n) : Fm PTm n := outsideAt 70 q S H j

private def query (w : ℕ) (q y N S i j : PTm n) : Fm PTm n :=
  let J := reportJT q y
  let H := J+num 8
  le (unit (num w)*height j (S*H)) S ⟶ minimumAt q J (resolutionT q (reportLT N) H) S H i j

ipra_subst query [subst_reportJT,subst_reportLT,subst_minimumAt,PrincipalTaylorPrescribedAcceptance.subst_resolutionT,
  subst_unit,height,Foundations.GapDecision.zabs,Probability.Variance.ad,subst_le,
  PTm.subst_mul,PTm.subst_add,PTm.subst_monus,PTm.subst_num]

private theorem move {a b : PTm n} (w : ℕ) (y N S i j : PTm n) (e : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] query w a y N S i j) : Γ ⊢[PRAAx] query w b y N S i j := by
  let up (v : PTm n) := Syn.shift v
  let P := query w (var 0) (up y) (up N) (up S) (up i) (up j)
  have inst (v : PTm n) : P.subst (Syn.inst v) = query w v y N S i j := by
    simp only [up,P,subst_query,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact inst b ▸ Foundations.BoundedSyntaxBackwardInduction.inst_congr P e ((inst a).symm ▸ h)

private theorem miss {A B : Fm PTm n} (a : Γ ⊢[PRAAx] neg A) (b : Γ ⊢[PRAAx] neg B) :
    Γ ⊢[PRAAx] neg (A ⋎ B) :=
  .impI (Prf.hyp0.orE (a.wk.wk.impE Prf.hyp0) (b.wk.wk.impE Prf.hyp0))

private theorem select (q : PTm n) (P : Fm PTm n) (ms : List ℕ)
    (hit : ∀ m ∈ ms, Γ ⊢[PRAAx] (q ≐ num m) ⟶ P) : Γ ⊢[PRAAx] P ⋎ neg (matchesAny q ms) := by
  induction ms with
  | nil => exact .orI₂ (.impI Prf.hyp0)
  | cons m ms ih =>
    have first := hit m List.mem_cons_self
    have rest := ih (fun x h => hit x (List.mem_cons_of_mem _ h))
    refine (eq_or_ne q (num m)).orE (.orI₁ (first.wk.impE Prf.hyp0)) ?_
    exact rest.wk.orE (.orI₁ Prf.hyp0) (.orI₂ (miss Prf.hyp1 Prf.hyp0))

private theorem prefix_for (m : ℕ) (hm : m ∈ moduli) : SmallOrdinateRawFloor.realPrefix m := by
  simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SmallOrdinateRawFloor.of_two 3 2 SmallCharacterPeriods.three (by decide) (by decide)
  · exact SmallOrdinateRawFloor.of_two 4 3 SmallCharacterPeriods.four (by decide) (by decide)
  · exact SmallOrdinateRawFloor.of_four 5 1 3 FourUnitCharacterCertificates.five
  · exact SmallOrdinateRawFloor.of_two 6 5 SmallCharacterPeriods.six (by decide) (by decide)
  · exact SmallOrdinateRawFloor.of_four 8 2 5 FourUnitCharacterCertificates.eight
  · exact SmallOrdinateRawFloor.of_four 10 2 7 FourUnitCharacterCertificates.ten
  · exact SmallOrdinateRawFloor.of_four 12 4 7 FourUnitCharacterCertificates.twelve

private theorem dispatch (w : ℕ) (q y N S i j : PTm n)
    (atModulus : ∀ m ∈ moduli, Γ ⊢[PRAAx] query w (num m) y N S i j) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] outsideAt w q S H j ⟶ T) → (Γ ⊢[PRAAx] T) := by
  intro J H T prior
  have cases := select (Γ := Γ) q (query w q y N S i j) moduli
    (fun m hm => .impI (move w y N S i j Prf.hyp0.eqSymm (atModulus m hm).wk))
  refine cases.orE ?_ (prior.wk.impE (.orI₁ Prf.hyp0))
  have ready : query w q y N S i j :: Γ ⊢[PRAAx] query w q y N S i j := Prf.hyp0
  exact (lt_or_le S (unit (num w)*height j (S*H))).orE (prior.wk.wk.impE (.orI₂ Prf.hyp0))
    (ready.wk.impE Prf.hyp0)

/-- Discharge every named modulus in the common band in the original report. -/
theorem minimum_of_outside (q y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] outside q S H j ⟶ T) → (Γ ⊢[PRAAx] T) := by
  apply dispatch 94 q y N S i j
  intro m hm
  have real : SmallOrdinateRawFloor.realPrefix m := prefix_for m hm
  simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at hm
  exact .impI (SmallOrdinateReport.minimum m real (by omega) (by omega) y N S i j hS.wk half.wk right.wk Prf.hyp0)

/-- Discharge every named modulus in the common band in the original report. -/
theorem minimum_of_outside_wide (q y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] outsideWide q S H j ⟶ T) → (Γ ⊢[PRAAx] T) := by
  apply dispatch 70 q y N S i j
  intro m hm
  have real : SmallOrdinateRawFloor.realPrefix m := prefix_for m hm
  simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at hm
  exact .impI (SmallOrdinateReport.minimum_wide m real (by omega) (by omega) y N S i j hS.wk half.wk right.wk Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateBandDispatch
