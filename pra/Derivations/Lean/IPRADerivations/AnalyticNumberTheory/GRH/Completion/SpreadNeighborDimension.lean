import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMassScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCandidateSeries

/-! Compare the two dimensions using the finite candidate programs.
The source cardinality uses the lower rank, and the target uses
the upper rank and the two-place degree numerator. Only one
candidate at the upper rank is needed for nonvanishing. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def initial (A : Program) (k x : PTm n) := inst2 A.install.total k x
def finalMass (A : Program) (k ρ x : PTm n) := A.initial (k+(two*ρ+one)) x
def clearing (A : Program) (k x : PTm n) := inst1 A.install.den (pairT k x)
def targetSize (A : Program) (b w H u k f ρ x : PTm n) :=
  numerator b w H u k f ρ (A.finalMass k ρ x)

ipra_subst initial
ipra_subst finalMass [subst_initial]
ipra_subst clearing [subst_inst1]
ipra_subst targetSize [subst_numerator,subst_finalMass]

theorem dimension (A : Program) (split : PTm 1)
    (G d L b q r N k f ρ w u H P Q B C x D W a : PTm n)
    (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (hd : Γ ⊢[PRAAx] le one D)
    (clock : Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ)))
    (h : Γ ⊢[PRAAx] A.frames x)
    (ht : Γ ⊢[PRAAx] lt (k+(two*ρ+one)) (inst1 A.height x))
    (ha : Γ ⊢[PRAAx] le one (inst1 A.counts (pairT (k+(two*ρ+one)) x)))
    (c : Γ ⊢[PRAAx] A.candidates split x D f a k (two*ρ+one))
    (card : Γ ⊢[PRAAx] cardinalities G d L k N f ρ B C (A.initial k x)
      (A.targetSize b w H u k f ρ x) (A.clearing k x)) :
    let S := factorials k f ρ
    Γ ⊢[PRAAx] dimensions G d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (A.initial k x*S) (A.targetSize b w H u k f ρ x) (A.clearing k x*S) := by
  intro S
  have hk : Γ ⊢[PRAAx] le one k := arith.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hf := arith.andE₁.andE₂.andE₂.andE₂.andE₁
  have v := volume_of_candidates W h hk ht hf hd clock c
  have mass := rescale b k f ρ w u H P Q (A.initial k x) (A.finalMass k ρ x) (total_positive h ht ha) v
  have hw : Γ ⊢[PRAAx] le one (A.clearing k x) :=
    denominator_positive (A := A.install) k (compact_frames h)
  exact SpreadLinkReserve.scale G d L b q r N k f ρ w u H P Q _ _ _ B C _ arith (cleared hw card) mass

#print axioms dimension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
