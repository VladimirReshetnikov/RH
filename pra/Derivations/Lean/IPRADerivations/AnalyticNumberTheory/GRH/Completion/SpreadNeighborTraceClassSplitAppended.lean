import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitExtension

/-! Trace agreement on the enlarged class follows from agreement on the previous ordinary representative. The new chart comes from the split-prime construction, so it requires no additional input from the class list. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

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

theorem appended (e : Γ ⊢[PRAAx] inst1 R y ≐ succ r) (u : Γ ⊢[PRAAx] inst1 M y ≐ m)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] N ≐ m+L)
    (h : Γ ⊢[PRAAx] agrees B T m D r f y) (g : Γ ⊢[PRAAx] agrees C K L D zero f y) :
    Γ ⊢[PRAAx] agrees (adjoin R M B C) (enlarged T K c m N) N D (succ r) f y := by
  unfold agrees row
  ipra_enter [hj,hi] with [e,u,hc,hd,hN,h,g] using [subst_enlarged,subst_holds,subst_cell,subst_data,
    subst_inst1,subst_agrees]
  ipra_rw [extend_gram R M B C _ _ _ _ e,u] using [subst_holds,subst_data,subst_front,subst_tail]
  exact extension_entry B C hc hd hN hi hj h g

theorem adjoin_shape (u : Γ ⊢[PRAAx] inst1 M y ≐ m) (hN : Γ ⊢[PRAAx] N ≐ m+L)
    (g : Γ ⊢[PRAAx] shape C L D y) :
    Γ ⊢[PRAAx] shape (adjoin R M B C) N D y := by
  simp only [shape,adjoin,inst1,PTm.subst_add]
  exact .andI ((congrAdd u g.andE₁).eqTrans hN.eqSymm) g.andE₂

theorem adjoin_chart (P Q : PTm 1)
    (e : Γ ⊢[PRAAx] inst1 R y ≐ succ r) (u : Γ ⊢[PRAAx] inst1 M y ≐ m)
    (hc : Γ ⊢[PRAAx] le one c) (hN : Γ ⊢[PRAAx] N ≐ m+width (inst1 Q y))
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 P y)) (hq : Γ ⊢[PRAAx] le two (inst1 Q y))
    (ap : Γ ⊢[PRAAx] rem (inst1 P y) (progression (inst1 Q y)) ≐ one)
    (h : Γ ⊢[PRAAx] agrees B T m (inst1 P y*inst1 P y) r (phi (inst1 Q y)) y) :
    let q := inst1 Q y
    let p := inst1 P y
    let Z := adjoin R M B (basis P Q)
    Γ ⊢[PRAAx] shape Z N (p*p) y ⋏ agrees Z (enlarged T (reference q) c m N) N (p*p) (succ r) (phi q) y :=
  .andI (adjoin_shape R M B _ u hN (basis_shape P Q y))
    (appended R M B _ e u hc (square_bound hp) hN h (agrees_at P Q y hp hq ap))

#print axioms adjoin_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
