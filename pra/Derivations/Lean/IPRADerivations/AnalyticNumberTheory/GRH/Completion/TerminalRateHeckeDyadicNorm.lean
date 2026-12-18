import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeUniformJets
import IPRADerivations.Foundations.BinaryRatio

/-! # Optimal binary numerator for a flat norm

Use the full half-rank and zero weight offsets. Choose the same level
factor H for both denominators. The numerator of the main norm is the
least power of two paying the jet test. Its only possible prime factor
is two, independently of its size. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total_pos subst_total)
open LeanProofs.IPRA.Foundations.BinaryRatio (powerDigits subst_powerDigits power_covers)
open FactorialSupport (ratioBelow subst_ratioBelow ratio_of_below below_pow below_of_lt)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (atIndex atPair Scale)

variable {Γ : List (Fm PTm 1)}

def clamped (r : PTm 1) := monus r (monus r r)

def liftExponent (T u f b w r Y M L E V : PTm 1) :=
  normExponent T f (Y*jetPrice u f b w (succ (fstT (var 0))) r (clamped r) M L E V)

def powerRows (r H k : PTm 1) : FlatRows :=
  ⟨atIndex r,zero,Syn.shift (pred (pw two k)),Syn.shift (pred H),zero,zero⟩

def levelFactor (s : Inputs) (x q p : PTm 1) :=
  let r := atIndex (auxiliaryRank x)
  flatFactor (atIndex q) (atIndex p) r (atIndex (fullCount s.leftModulus x)) (clamped r)

def jetDigits (s : Inputs) (x : PTm 1) (S : Scale) (u b w Y M L V E : PTm 1) :=
  let T := S.index.U * S.index.F
  let f := atIndex (fullCount s.leftModulus x)
  let r := atIndex (auxiliaryRank x)
  powerDigits T (liftExponent T (atIndex u) f (atIndex b) (atIndex w) r
    (atIndex Y) (atIndex M) (atIndex L) (atIndex E) (atIndex V))

def dyadicRows (s : Inputs) (x q p : PTm 1) (S : Scale) (u b w Y M L V E : PTm 1) :=
  powerRows (atIndex (auxiliaryRank x)) (levelFactor s x q p) (jetDigits s x S u b w Y M L V E)

theorem pair_shift (x : PTm 1) : atPair (Syn.shift x) = atIndex x := by
  unfold atPair inst2 atIndex scalarAt
  rw [Syn.subst_shift]
  congr 1
  funext i
  fin_cases i
  rfl

theorem pair_pred (x : PTm 1) :
    atPair (succ (Syn.shift (pred x))) = succ (pred (atIndex x)) := by
  have e : atPair (succ (Syn.shift (pred x))) = succ (atPair (Syn.shift (pred x))) :=
    PTm.subst_succ _ _
  rw [e,pair_shift]
  simp only [atIndex,scalarAt,PTm.subst_pred]

theorem at_power (k : PTm 1) :
    Γ ⊢[PRAAx] atPair (succ (Syn.shift (pred (pw two k)))) ≐ pw two (atIndex k) := by
  have h := Common.pos_of_one_le (pw_one_le (Γ := Γ) Common.one_le_two (atIndex k))
  simpa only [pair_pred,atIndex,scalarAt,pw,subst_ap2,PTm.subst_succ,two,one,PTm.subst_zero] using h.eqSymm

theorem level_at (s : Inputs) (x q p : PTm 1) :
    let r := idx (auxiliaryRank x)
    atIndex (levelFactor s x q p) =
      flatFactor (idx q) (idx p) r (idx (fullCount s.leftModulus x)) (clamped r) := by
  simp only [levelFactor,flatFactor,idx,atIndex,scalarAt,subst_total,clamped,pw,subst_ap2,
    PTm.subst_monus,PTm.subst_num,PTm.subst_mul]

theorem at_denominator (H : PTm 1) (h : Γ ⊢[PRAAx] le one (atIndex H)) :
    Γ ⊢[PRAAx] atPair (succ (Syn.shift (pred H))) ≐ atIndex H := by
  simpa only [pair_pred] using (Common.pos_of_one_le h).eqSymm

theorem level_positive (s : Inputs) (x q p : PTm 1)
    (hq : Γ ⊢[PRAAx] le two (idx q)) (hp : Γ ⊢[PRAAx] le two (idx p)) :
    Γ ⊢[PRAAx] le one (atIndex (levelFactor s x q p)) := by
  rw [level_at]
  exact Common.one_le_mul _ _ (total_pos _ _ hq hp)
    (pw_one_le (Common.one_le_mul _ _ (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hp)) _)

private theorem digits_congr (T f Y : PTm 1) {a b : PTm 1} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] powerDigits T (normExponent T f (Y*a)) ≐ powerDigits T (normExponent T f (Y*b)) := by
  unfold normExponent
  ipra_rw [h] using [subst_powerDigits]

theorem digits_at (s : Inputs) (x : PTm 1) (S : Scale) (u b w Y M L V E : PTm 1) :
    let T := S.index.index.U * S.index.index.F
    let f := idx (fullCount s.leftModulus x)
    let r := idx (auxiliaryRank x)
    let J := idx Y * mainJets (weights (idx b) r zero) (weights (idx w) r zero)
      (idx u) f (var 0) (clamped r) (idx M) (idx L) (idx E) (idx V)
    Γ ⊢[PRAAx] atIndex (jetDigits s x S u b w Y M L V E) ≐ powerDigits T (normExponent T f J) := by
  intro T f r J
  unfold J
  have h := uniform_main (Γ := Γ) (idx u) f (idx b) (idx w) r (clamped r) (idx M) (idx L) (idx E) (idx V)
  refine Prf.eqTrans ?_ (digits_congr T f (idx Y) h.eqSymm)
  simp only [jetDigits,liftExponent,idx,atIndex,scalarAt,Scale.index,subst_powerDigits,normExponent,
    subst_jetPrice,clamped,subst_fstT,Syn.subst_var,PTm.subst_succ,PTm.subst_zero,one,two,
    PTm.subst_monus,PTm.subst_num,PTm.subst_mul,PTm.subst_add]
  exact .eqRefl _

#print axioms at_power
#print axioms at_denominator
#print axioms level_positive
#print axioms digits_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows
