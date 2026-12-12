import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonEnvelope

/-! From any tight point the next segment has negative slope
at least the first remaining scaled valuation. At a strict drop
we can use the corresponding coefficient in the secant test.
Ties are traversed by the finite run argument. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonMatch

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Products (fact)
open RationalPrimeValuation (value subst_value)
open TerminalNewtonEnvelope (estimates tight ordinate tail after_flat subst_estimates subst_tight)
open TerminalNewtonPath (walk subst_walk)
open TerminalNewtonPrefix (subst_zle subst_val)
open TerminalNewtonRun (flat subst_flat)
open TerminalNewtonSecant (amount at_coefficient occupied)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst amount [fact,quo,subst_entry,subst_value]

private theorem pay (V : ZB) (P p L m y j k : PTm n)
    (left : Γ ⊢[PRAAx] tight V P p L m y j)
    (right : Γ ⊢[PRAAx] tight V P p L m y k)
    (eq : Γ ⊢[PRAAx] flat V y j k) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (monus k j)*(V.val j y-ZT.ofNat zero))
      (ZT.ofNat (fact L)*(value p (entry P j)-value p (entry P k))) := by
  ipra_zle [ordinate,tail] 0 with ZT.toZ_eq left.andE₂ - ZT.toZ_eq right.andE₂ + ZT.toZ_eq eq

theorem at_drop (V : ZB) (P p L m y i k : PTm n)
    (hw : Γ ⊢[PRAAx] le one (monus (walk P p m (succ i)) (walk P p m i)))
    (hL : Γ ⊢[PRAAx] le (walk P p m (succ i)) L)
    (hj : Γ ⊢[PRAAx] lt (walk P p m i) k) (hk : Γ ⊢[PRAAx] le k m)
    (left : Γ ⊢[PRAAx] tight V P p L m y (walk P p m i))
    (right : Γ ⊢[PRAAx] tight V P p L m y k)
    (eq : Γ ⊢[PRAAx] flat V y (walk P p m i) k) :
    Γ ⊢[PRAAx] zle (V.val (walk P p m i) y)
      (amount P p L (walk P p m i) (walk P p m (succ i))) := by
  have c := at_coefficient P p m L i k (V.val (walk P p m i) y) (ZT.ofNat zero) hw hL hj hk
    right.andE₁ (pay _ _ _ _ _ _ _ _ left right eq)
  ipra_zle zsl c

theorem floor (V : ZB) (P p L m y i : PTm n)
    (env : Γ ⊢[PRAAx] estimates V P p L m y)
    (hw : Γ ⊢[PRAAx] le one (monus (walk P p m (succ i)) (walk P p m i)))
    (hm : Γ ⊢[PRAAx] le (walk P p m (succ i)) m)
    (hL : Γ ⊢[PRAAx] le m L)
    (left : Γ ⊢[PRAAx] tight V P p L m y (walk P p m i)) :
    Γ ⊢[PRAAx] zle (V.val (walk P p m i) y)
      (amount P p L (walk P p m i) (walk P p m (succ i))) := by
  apply TerminalNewtonRun.finish V m y _ _ env.andE₁ (occupied hw hm)
  have cap := le_trans hm hL
  unfold TerminalNewtonRun.step
  ipra_enter [hj,hk,eq] with [env,hw,cap,left] using
    [subst_estimates,subst_tight,subst_walk,subst_flat,LeanProofs.IPRA.InductTactics.ztShift,subst_amount]
  ipra_scope k sh Δ shifting [P,p,L,m,y,i]
  have decision := after_flat V P' p' L' m' y' (walk P' p' m' i') k env hj hk eq
  ipra_cases decision as [right,again] with [hw,cap,hj,hk,left,eq]
  · exact .orI₁ (at_drop V P' p' L' m' y' i' k hw cap hj hk left right eq)
  · exact .orI₂ again

#print axioms floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonMatch
