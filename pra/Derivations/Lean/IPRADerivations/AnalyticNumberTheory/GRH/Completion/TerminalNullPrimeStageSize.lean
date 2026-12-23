import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageThreshold
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.NetPriceBudget

/-! # Uniform price bounds for one prime stage

Only the adjusted signed cost depends on the choice of filling.
The higher-column term and remaining surcharge can be paid without
computing the sizes of the selected sets. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ClassOneMarks (live_size)
open PrimeRemainderPlaceWeights (place_weight_bounds offWeight)
open ReducedResidues (labels)
open TerminalNullChoice.Stage (columnOffset boxOffset)
open Totient (phi)
open LeanProofs.IPRA.Analysis.GradedExponential (net_price_of_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_column_le (D q places x N b B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (D*N) b) :
    Γ ⊢[PRAAx] le (columnTotal (residueWeights D places x N b) B (phi D)) (phi D*(b+B)) := by
  apply sum_le_uniform_bound columnRow
  ipra_enter [hi] with [hD,hx,hN,hb,div] using [subst_residueWeights,phi,dvd,rem]
  ipra_scope i sh Δ shifting [D,places,x,N,b]
  have reads := actual_weights (Γ := Δ) D' (Syn.shift q) places' x' N' b'
  ipra_specialize reads at i as row with [hi] using [weightRows,subst_weightAt]
  have cap := (place_weight_bounds (TerminalOriginalPrimeGain.selected places' (entry (labels D') i))
    D' x' N' b' hD hx hN hb div).andE₂.andE₂.andE₁
  ipra_rw [column_row_at]
  exact add_le_add_right _ (le_congr row.andE₂.eqSymm (.eqRefl _) cap)

namespace PrimeStage

variable (a : PrimeStage n)

theorem price_bound (L V R H X cost w : PTm n) (W : ZT n)
    (ok : Γ ⊢[PRAAx] a.valid)
    (positive : Γ ⊢[PRAAx] le one R) (rate : Γ ⊢[PRAAx] le V R)
    (level : Γ ⊢[PRAAx] le (num 11*H) X) :
    let B := columnOffset a.m a.h a.j a.g
    let J := boxOffset a.m a.h a.j a.g
    let Q := phi a.D
    let U := Q*(a.x*a.b)
    let A := offWeight a.x a.N a.b*markedCount a.q a.D a.marks
    (Γ ⊢[PRAAx] le (L*(a.b+B)) (a.x*a.b)) →
    (Γ ⊢[PRAAx] le (a.N*L*(B+J)) (a.x*a.b)) →
    (Γ ⊢[PRAAx] le (a.p*L*a.exceptional) (num 3*U)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (a.p*L*two)*(ZT.ofNat (w+cost)-W))
      (ZT.ofNat (num 8*U+a.p*L*a.branch.step*A))) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat H*a.price L V cost w W) (ZT.ofNat (two*U*X*R))) := by
  intro B J Q U A size offset initial fee
  have stride : Γ ⊢[PRAAx] le a.branch.step two := by
    cases a.branch
    · exact le_refl _
    · exact Common.one_le_two
  dsimp only [price]
  refine net_price_of_bounds stride positive level fee ?_ ?_ ?_
  · have cap := le_of_lt (a.active_count_lt ok)
    ipra_le [U,Q,B,J] 𝔞 (L*Q*(B+J))*sl cap + 𝔞 Q*sl offset + sl initial
  · unfold valid at ok
    ipra_rcases ok as ⟨_,_,hD,hx,hN,hb,div,_⟩
    have cols := residue_column_le a.D a.q a.places a.x a.N a.b B hD hx hN hb div
    ipra_le [U,Q,B] 𝔞 L*sl cols + 𝔞 Q*sl size
  · have bound := Common.mul_le_mul rate (live_size a.q a.D a.marks)
    ipra_le [U,Q] 𝔞 (a.x*a.b)*sl bound

#print axioms price_bound

end PrimeStage
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
