import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentSite

/-! A one-variable moment may be used independently of the bound
on its exponent. The bound is needed for the indicator identity. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorLift (gate subst_gate kernel subst_kernel left subst_left scalarBody scalar_at)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalReciprocal (power subst_power power_canonical)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localData (W l U j : PTm n) := pairT (pairT W l) (pairT U j)
ipra_subst localData

def localBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  qmul (kernel (fstT x) (sndT x) (fstT y) (var 0)) (power (gridPoint (var 0)) (sndT y))

def localSum (W l U j : PTm n) :=
  GaussianRationalFiniteSum.sum localBody (succ U) (localData W l U j)
ipra_subst localSum [GaussianRationalFiniteSum.subst_sum]

theorem local_at (W l U j u : PTm n) :
    Γ ⊢[PRAAx] inst2 localBody u (localData W l U j) ≐
      qmul (kernel W l U u) (power (gridPoint u) j) := by
  simp only [inst2,localData,localBody,subst_qmul,subst_kernel,subst_power,subst_gridPoint,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT W l) (pairT U j)
  have h := snd_pair (Γ := Γ) (pairT W l) (pairT U j)
  refine qmul_congr ?_ (congrAp2 GaussianRationalReciprocal.powerF h.sndE (.eqRefl _))
  ipra_congr (kernel (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [a.fstE,a.sndE,h.fstE,.eqRefl u] using [subst_kernel]

theorem local_row (p J c F w U b e s : PTm n) :
    Γ ⊢[PRAAx] localSum (siteWeight p J c s) (digit F w s) U (digit b e s) ≐
      GaussianRationalFubini.row coupled s (succ U) (pairT (left p J c F w U) (pairT b e)) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hu] using [subst_pairT,subst_localData,subst_digit,subst_siteWeight,subst_left]
  rw [← GaussianRationalFubini.row_body_at]
  exact (local_at _ _ _ _ _).eqTrans ((GaussianRationalFubini.row_entry _ _ _ _).eqTrans
    (site_term _ _ _ _ _ _ _ _ _ _)).eqSymm

#print axioms local_at
#print axioms local_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
