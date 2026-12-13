import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathAtoms

/-! Each position of the product has a fixed address. The mixed-radix
routes and every index here are independent of the sample. -/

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

def atomShift (p N J m R i t : PTm n) := quo t (mixWidth (xiChoices p N J m) R i)
ipra_subst atomShift

def atomJump (p N J m R k i t j : PTm n) :=
  let M := xiChoices p N J m
  let w := mixWidth M R i
  jumpSize R (routeWord M R i (monus k (quo t w)) (rem t w)) j
ipra_subst atomJump

def atomDegree (p N J m R k i t j h : PTm n) :=
  let L := repeatedCount p J m
  let y := spotChoice p N J m R i t j
  let a := spotSlot p N J m R i t j
  routeDegree (pathRadix N L) (chosenPath N L y) (pw p (entry J a)) (atomJump p N J m R k i t j) h
ipra_subst atomDegree

theorem atom_last_at (p W N A J B m R k i t q : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ i * succ (repeatedCount p J m)) :
    Γ ⊢[PRAAx] inst2 atomBody q (atomData p W N A J B m R k i t) ≐ entry W (atomShift p N J m R i t) := by
  ipra_rw [hq] using [subst_inst2]
  exact end_weighted_last _ _ _ _

theorem atom_before (p W N A J B m R k i t q : PTm n)
    (hq : Γ ⊢[PRAAx] lt q (i * succ (repeatedCount p J m))) :
    let L := repeatedCount p J m
    let j := quo q (succ L)
    let h := rem q (succ L)
    Γ ⊢[PRAAx] inst2 atomBody q (atomData p W N A J B m R k i t) ≐
      pathAtom p N A J B L (atomJump p N J m R k i t j) (spotChoice p N J m R i t j) h := by
  intro L j h
  exact (end_weighted_before _ _ _ _ _ hq).eqTrans
    ((rectangle_body_at _ _ _ _).eqTrans (path_grid_at p N A J B m R _ _ j h))

#print axioms atom_last_at
#print axioms atom_before

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
