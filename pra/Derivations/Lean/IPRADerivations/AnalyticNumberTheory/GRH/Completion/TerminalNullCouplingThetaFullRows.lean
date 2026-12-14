import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullCorrection

/-! # One lifted Taylor program supplies the entire family of reduced rows

The program uses the same coefficient generator and lifted matrix
at every row. The coefficient and matrix checks are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftedData (q F R S d L P x : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT d L) (pairT P x))
ipra_subst liftedData

def liftedBody (f : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let e := sndT (sndT (var 1))
  let B := networkForm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT e) (var 0)
  taylorAt f (fstT a) (sndT a) (fstT b) (sndT b)
    (wordLength (fstT c) (sndT c)) (succ (fstT c)) B (sndT e)

theorem lifted_body_at (f : PTm 2) (q F R S d L P x h : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftedBody f) h (liftedData q F R S d L P x) ≐
      taylorAt f q F R S (wordLength d L) (succ d) (networkForm q F R S d L P h) x := by
  ipra_eval [liftedBody,liftedData,subst_taylorAt,subst_wordLength,subst_networkForm]

def residueMatrix (p F H L P M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    residueRow (Syn.shift p) (Syn.shift F) (Syn.shift L) (Syn.shift P) (Syn.shift M) (var 0))
ipra_subst residueMatrix [Syn.subst_shift,Syn.shift_subst,subst_residueRow]

theorem full_rows (f : PTm 2) (q p F R S t d L P M H x C X T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hT : Γ ⊢[PRAAx] le T d) (cut : Γ ⊢[PRAAx] lt d (pw p T))
    (rows : Γ ⊢[PRAAx] residueMatrix p F H L P M)
    (coeff : Γ ⊢[PRAAx] projectedTable f p F d x (inertSeries p F (residueRelation q p F R) t d C X)) :
    let r := residueRelation q p F R
    Γ ⊢[PRAAx] extendedRows projectBody (liftedBody f) p F r t d L (positiveGaps two T)
      (inertTable p F r t T C X) T M H (pairT p F) (liftedData q F R S d L P x) := by
  intro r
  unfold extendedRows r
  ipra_enter [hi] with [hq,hp,hd,hF,hR,hT,cut,coeff] using [subst_prime,dvd,pw,subst_jetMap,
    subst_inst2,subst_wordLength,subst_liftedData,subst_projectedTable,subst_inertSeries,
    subst_residueRelation,FiniteSeries.subst_familyData,subst_variableTable,subst_positiveGaps,
    subst_inertTable]
  refine (jet_map_congr projectBody _ _ (lifted_body_at f _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (form_series_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  exact full_correction f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hp hd hF hR hT cut
    (rows.allOpen.wk.impE hi) coeff

#print axioms lifted_body_at
#print axioms full_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
