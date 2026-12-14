import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuarticThree
import IPRADerivations.Algebra.FiniteSeries.PrimeRootSeparation

/-! # The five Fourier points in the iterated quadratic extension at three

Use the normalized fifth root for all exponents. Write q as a
separate argument so that the residue case can use 3 directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num num_le)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse subst_primePowerInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quarticFifth (q p D k s t : PTm n) :=
  let J := two*D
  let F := two*J
  let u := pred q * primePowerInverse p k two
  let T := quarticRelation q p D s u
  let X := quarticParameter q p D s t u
  let Y := doubleParameter q J T t
  let Z := MonicBasis.basis q F one
  fifthWitness q F T t X Y Z (primePowerInverse p k (num 32)) (num 8*k)
ipra_subst quarticFifth [subst_primePowerInverse,subst_quarticRelation,subst_quarticParameter,
  subst_doubleParameter,MonicBasis.subst_basis,subst_fifthWitness]

theorem quartic_separation (q k s t : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (eq : Γ ⊢[PRAAx] q ≐ pw (num 3) k) :
    let p : PTm n := num 3
    let D := inertDegree p
    let F := two*(two*D)
    let T := quarticRelation q p D s (pred q * primePowerInverse p k two)
    Γ ⊢[PRAAx] separatedPowers q F T t (quarticFifth q p D k s t) (num 5) := by
  intro p D F T
  unfold T
  ipra_rw [eq] using [subst_separatedPowers,subst_quarticRelation,subst_quarticFifth]
  have hp : Γ ⊢[PRAAx] le two p := num_le (a := 2) (b := 3) (by decide)
  have pos := le_trans Common.one_le_two (le_trans hp (le_base_pw hk))
  have hD : Γ ⊢[PRAAx] le two D := inert_three_width
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have hF := le_trans Common.one_le_two (doubled_degree _ (le_trans Common.one_le_two hJ))
  have data := quartic_three_fifth k s t hk
  exact prime_root_separation p k F _ t _ (num 5) _ hp hk hF (double_relation_lt _ _ _ pos)
    (prime_num 5 2 (by decide) (by decide) (by decide))
    data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂.andE₂

#print axioms quartic_separation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
