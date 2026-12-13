import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathRectangle

/-! Use one row per outer slot. Its initial segment consists of the
individual gamma factors, padding is by units, and the last entry is
the coupling weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (multiply subst_multiply select subst_select select_zero select_one)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Totatives (sg_lt sg_le)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def jumpFactor (A R w K k b L h : PTm n) :=
  select (eqb h L) (select (Signum.sg (monus K h)) scalarOne (entry A (routeDegree R w K k h))) b
ipra_subst jumpFactor [Signum.sg]

def pathAtom (p N A J B L k t h : PTm n) :=
  let a := chosenSlot N L t
  jumpFactor (entry A a) (pathRadix N L) (chosenPath N L t) (pw p (entry J a)) k (entry B a) L h
ipra_subst pathAtom

def pathGrid : PTm 3 :=
  let x := var 2
  let M := fstT x
  let u := fstT (sndT x)
  let y := sndT (sndT x)
  let z := sndT (sndT y)
  let a := fstT (fstT z)
  let b := sndT (fstT z)
  let R := sndT (fstT y)
  let v := fstT (sndT y)
  let t := digit M u (var 0)
  pathAtom (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b)) (sndT z)
    (jumpSize R v (var 0)) t (var 1)

def gridInputs (p N A J B m R v u : PTm n) :=
  pairT (xiChoices p N J m) (pairT u (xiWalk p N A J B m R v))
ipra_subst gridInputs

theorem path_grid_at (p N A J B m R v u j h : PTm n) :
    Γ ⊢[PRAAx] inst3 pathGrid j h (gridInputs p N A J B m R v u) ≐
      pathAtom p N A J B (repeatedCount p J m) (jumpSize R v j) (digit (xiChoices p N J m) u j) h := by
  ipra_eval [pathGrid,gridInputs,xiWalk,walkData,xiRowsData,xiData,subst_pathAtom,subst_digit,subst_jumpSize]

theorem jump_factor_live (A R w K k b L h : PTm n) (hk : Γ ⊢[PRAAx] lt h K)
    (hl : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] jumpFactor A R w K k b L h ≐ entry A (routeDegree R w K k h) :=
  (select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt (le_trans hk hl)))).eqTrans
    (select_one _ _ _ (sg_lt hk))

theorem jump_factor_pad (A R w K k b L h : PTm n) (hk : Γ ⊢[PRAAx] le K h)
    (hl : Γ ⊢[PRAAx] lt h L) :
    Γ ⊢[PRAAx] jumpFactor A R w K k b L h ≐ scalarOne :=
  (select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt hl))).eqTrans (select_zero _ _ _ (sg_le hk))

theorem jump_factor_weight (A R w K k b L : PTm n) :
    Γ ⊢[PRAAx] jumpFactor A R w K k b L L ≐ b :=
  select_one _ _ _ (eqb_of_eq (.eqRefl _))

#print axioms path_grid_at
#print axioms jump_factor_live
#print axioms jump_factor_pad
#print axioms jump_factor_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
