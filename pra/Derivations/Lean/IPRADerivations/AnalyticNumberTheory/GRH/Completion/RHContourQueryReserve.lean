import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPrimitiveUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinLogCell

/-! Pay the three explicit contour integrals from the optional clock
reserve. The binary length of the endpoint comes from the original
short cutoff, independently of the panel and logarithm clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryReserve

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RHContourMellinLogCell (cellCost dropCost powerCost)
open RHContourMellinPrimitiveUnit (meshCost)
open RHContourShortCutoff (bits)
open RHContourShortGrid (cutoff gridClock logClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (T L m : PTm n) :=
  num 4+L+m+binaryLength (T*num 14)+binaryLength (meshCost (num 8) T)+
    binaryLength (meshCost (num 9) T)+binaryLength (T*cellCost (num 8) T L)

def reserve (q b m : PTm n) := cost (cutoff q b (succ m)) (bits q b (succ m)) m

def guards (q d b m e : PTm n) : Fm PTm n :=
  let L := bits q b (succ m)
  let T := cutoff q b (succ m)
  let P := logClock q d b (succ m) e
  let v := gridClock q b (succ m) e
  let D := unit v
  let t := monus P v
  let l := m+binaryLength (T*num 14)
  le (num 10) D ⋏ le (v+v) P ⋏ le (v+v) t ⋏ le m t ⋏ le T (unit P) ⋏ le m P ⋏
    le (unit m) T ⋏ le (L*unit m) T ⋏ le (meshCost (num 8) T*unit m) D ⋏
    le (meshCost (num 9) T*unit m) D ⋏ le ((T*cellCost (num 8) T L)*unit m) D ⋏
    le (T*num 14*unit m) (unit l) ⋏ le l P

ipra_subst meshCost [PrimeRemainderMellinPowerCell.clockCost]
ipra_subst cellCost [dropCost,powerCost,PrimeRemainderMellinPowerCell.clockCost]
ipra_subst cost
ipra_subst reserve
ipra_subst guards

theorem tail (q b m : PTm n) :
    let T := cutoff q b (succ m)
    Γ ⊢[PRAAx] le (unit m) T ⋏ le (bits q b (succ m)*unit m) T := by
  intro T
  let k := RHContourShortCutoff.half q b (succ m)
  have h : Γ ⊢[PRAAx] le (succ m) k := by ipra_le! using [k,RHContourShortCutoff.half]
  have eq : Γ ⊢[PRAAx] T ≐ unit k*unit k := (Common.pw_one _).eqTrans (pw_add two _ _)
  have hm := unit_monotone h
  have left : Γ ⊢[PRAAx] le (unit m) (unit k) := unit_monotone (le_trans (le_succ_self _) h)
  have hk := DecayScheduleFeasible.le_unit_self (Γ := Γ) k
  refine .andI (le_congr (.eqRefl _) (Common.pw_one _).eqSymm
    (le_trans left (unit_monotone (le_add_right _ _)))) ?_
  exact le_congr (by dsimp only [bits,k,unit]; ipra_ring) eq.eqSymm (Common.mul_le_mul hk
    (le_congr (pw_succ two m) (.eqRefl _) hm))

private theorem charge (A m v : PTm n) (h : Γ ⊢[PRAAx] le (m+binaryLength A) v) :
    Γ ⊢[PRAAx] le (A*unit m) (unit v) :=
  le_trans (le_congr (mul_comm _ _) (pw_add two _ _).eqSymm
    (mul_le_mul_left (unit m) (binary_length_correct A).andE₁)) (unit_monotone h)

theorem paid (q d b m e : PTm n) (he : Γ ⊢[PRAAx] le (reserve q b m) e) :
    Γ ⊢[PRAAx] guards q d b m e := by
  let T := cutoff q b (succ m)
  let L := bits q b (succ m)
  let P := logClock q d b (succ m) e
  let v := gridClock q b (succ m) e
  ipra_rcases RHContourShortGrid.reserve (Γ := Γ) q d b (succ m) e as ⟨small,three⟩
  have hv : Γ ⊢[PRAAx] le (cost T L m) v := le_trans he small
  have cap : Γ ⊢[PRAAx] le v P := le_trans (by ipra_le!) three
  have gap := eq_add_of_le cap
  have twoV : Γ ⊢[PRAAx] le (v+v) (monus P v) := by ipra_le! with [three,gap] using [P,v]
  have hm : Γ ⊢[PRAAx] le m v := le_trans (by ipra_le! using [cost]) hv
  have hL : Γ ⊢[PRAAx] le L P := le_trans (by ipra_le! using [cost]) (le_trans hv cap)
  unfold guards
  ipra_split!
  · exact le_trans (show Γ ⊢[PRAAx] le (num 10) (num 16 : PTm n) by ipra_le!) (le_congr (pw_numeral 2 4) (.eqRefl _)
      (unit_monotone (le_trans (by ipra_le! using [cost]) hv)))
  · exact le_trans (by ipra_le!) three
  · exact twoV
  · exact le_trans hm (le_trans (le_add_right _ _) twoV)
  · exact le_congr (Common.pw_one _).eqSymm (.eqRefl _) (unit_monotone hL)
  · exact le_trans hm cap
  · exact (tail q b m).andE₁
  · exact (tail q b m).andE₂
  · exact charge _ _ _ (le_trans (by ipra_le! using [cost,T,L]) hv)
  · exact charge _ _ _ (le_trans (by ipra_le! using [cost,T,L]) hv)
  · exact charge _ _ _ (le_trans (by ipra_le! using [cost,T,L]) hv)
  · exact charge _ _ _ (le_refl _)
  · exact le_trans (by ipra_le! using [cost,T,L]) (le_trans hv cap)

#print axioms tail
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryReserve
