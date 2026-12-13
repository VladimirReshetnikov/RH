import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSchedule

/-! The local adjunction test for a rank in the computed ordinary conductor family. Only the ordinary representative needs a supplied chart at this prime. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open SpreadNeighborLinear (contract contract_at summand summand_at)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape data subst_data)
open SpreadNeighborTraceTable (gram address subst_address)
open SpreadNeighborTraceProducts (agrees row subst_agrees)
open SpreadNeighborIntegralResidue (holds subst_holds)

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadNeighborPadding (flag_off)
variable (R M : PTm 1) (B C : Basis) (U V W Z : PTm 2)
variable {r a b m f t : PTm n}

open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_eq recode_canonical)
open SourceCoefficientReductionSignedScalar (signed signed_zero subst_signed)
open SpreadNeighborAssembledForm (append subst_append)
open SpreadNeighborDiscriminantMatrix (scale scales scale_at subst_scale)
open SpreadNeighborClearing (reciprocal)
open SpreadNeighborReciprocalScale (cell_recovered subst_reciprocal)
open SpreadNeighborTraceProducts (basis_pair)
variable {D T L K N c : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborCyclotomic (conductorLattice form subst_form powerBasis subst_powerBasis)
open SpreadNeighborKronecker (kron subst_kron)
variable (Y : Family) (Q : PTm 1)

open SpreadNeighborTraceReduction (level level_guards ordinary_lower)
open FinalLevelPlaceCount (fullCount)
variable (X F : PTm 1)

theorem at_stage (r x t : PTm n) :
    let y := pairT (succ r) x
    let w := pairT (succ (succ r)) x
    let f := inst1 Y.places x
    let p := inst1 (schedule X F) y
    let D := p*p
    let Z := stageChart B Y X F
    (Γ ⊢[PRAAx] f ≐ fullCount (num 18480) (inst1 X x)) →
    (Γ ⊢[PRAAx] agrees B (inst2 Y.ordinary zero (pairT t y)) (inst1 Y.size y) D r f y) →
    (Γ ⊢[PRAAx] Primes.prime p ⋏ lt (inst1 F y) p ⋏
      shape Z (inst1 Y.size w) D y ⋏ agrees Z
        (inst2 (conductorLattice Y (level X)).forms zero (pairT one (pairT t w)))
        (inst1 Y.size w) D (succ r) f y) := by
  intro y w f p D Z count h
  ipra_obtain ⟨hp,ap,large⟩ := stage_prime (Γ := Γ) X F (succ r) x
  ipra_obtain ⟨hq,base,size⟩ := level_guards (Γ := Γ) X x
  refine .andI hp (.andI large ?_)
  exact representative (fstT (var 0)) Y.size B Y (level X) (schedule X F) (atOuter X)
    x t (at_outer X (succ r) x) (by
      simp only [inst1,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
      exact fst_pair _ _) (.eqRefl _) (count.eqTrans size) hp
    (ordinary_lower hq base).andE₁ ap h

#print axioms at_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
