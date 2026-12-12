import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialPaid

/-! The finite correction replaces the signed weights by their real
absolute values. Its contribution on a prefix ending at 2^j has a
bound depending only on j and on caps for K and κ. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open FinitePolePilotChain (diskCap)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (bounded qsub qsub_canonical)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourCorrectionMass (weights disk)
open RHContourInitialPaid (guards)
open RHContourInitialPrime (count)
open RHContourInitialSplit (table correction)
open RHContourInitialTransfer (source)
open RHContourMellinWindow (weight weightBody weight_at data subst_data subst_nodeDen)
open RHContourRealIndex (indexed read)
open RHContourRealMagnitude (magnitude slacks)
open RHContourRealPath (steps)
open RHContourRealShares (shares rows real)
open RHContourRowBound (amount all_rows_of_bounds)
open RationalGaussianEmbedding (axis subst_axis)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap (j U H : PTm n) :=
  let B := amount U H*unit j
  RHContourCorrectionMass.amount j (B+B)

ipra_subst cap [amount]

variable (g h : Grid) (r : PTm 1)

def terms := correction (indexed (shares h) r) (indexed (weightBody h) r)

private theorem read_term (i x y p C E K κ f : PTm n)
    (payload : Γ ⊢[PRAAx] scalarAt r x ≐ data y p C E K κ f) :
    let w := weight h i y p C E K κ f
    Γ ⊢[PRAAx] inst2 (terms h r) i x ≐ qsub (magnitude w) w := by
  intro w
  have e : inst2 (terms h r) i x =
      qsub (inst2 (shares h) i (scalarAt r x)) (inst2 (weightBody h) i (scalarAt r x)) := by
    rw [← read,← read]
    simp only [terms,correction,inst2,GaussianRationalMetric.subst_qsub]
  rw [e]
  ipra_rw [payload]
  exact qsub_congr (RHContourRealShares.read h i y p C E K κ f) (weight_at h i y p C E K κ f)

theorem coefficients (x y N I p C E K κ f B : PTm n)
    (den : Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h y)
    (payload : Γ ⊢[PRAAx] scalarAt r x ≐ data y p C E K κ f)
    (hI : Γ ⊢[PRAAx] le I N)
    (hK : Γ ⊢[PRAAx] axis K) (hκ : Γ ⊢[PRAAx] axis κ)
    (hf : Γ ⊢[PRAAx] axis (reciprocal f))
    (small : Γ ⊢[PRAAx] rows h N y p C E K κ f B) :
    Γ ⊢[PRAAx] weights g (terms h r) I x (B+B) := by
  unfold weights
  ipra_enter [hi] with [den,payload,hI,hK,hκ,hf] using [subst_nodeDen,subst_scalarAt,subst_axis,subst_data]
  have b := small.allOpen.wk.impE (lt_of_lt_of_le hi hI)
  ipra_scope i sh Δ shifting [y]
  have hb : Δ ⊢[PRAAx] le one (nodeDen h y') := unit_positive _
  have a := slacks _ _ _ hb (real h i y' _ _ _ _ _ _ hK hκ hf) (qsub_canonical _ _) b
  exact bound_congr (read_term h r _ _ _ _ _ _ _ _ _ payload).eqSymm (.eqRefl _) den.eqSymm
    (MetricTactics.bounded_difference_same hb a.andE₂.andE₂.andE₁ b)

theorem outer (x y k L m p W C E D K κ f U H I j d : PTm n)
    (ready : Γ ⊢[PRAAx] guards g h r x y k L m p W C E D K κ f U H)
    (hK : Γ ⊢[PRAAx] axis K) (hκ : Γ ⊢[PRAAx] axis κ) (hf : Γ ⊢[PRAAx] axis (reciprocal f))
    (hj : Γ ⊢[PRAAx] le j k) (hI : Γ ⊢[PRAAx] le I (panels h (unit j) y)) :
    Γ ⊢[PRAAx] le I (count g k x) ⋏
      diskCap (table g (terms h r) d I x) (steps W C E D+num 128) one (cap j U H) one := by
  unfold guards at ready
  ipra_rcases ready as ⟨route,_,room,den,off,payload,bK,bκ,bf,src,_⟩
  simp only [source] at src
  ipra_rcases src as ⟨zeroOff,lower,_,meshEq,height,_⟩
  have hm := le_congr (.eqRefl _) meshEq.eqSymm
    (Common.one_le_mul _ _ (by ipra_pos) (unit_positive _))
  have cut := le_trans (unit_monotone hj) (le_trans (le_succ_self _) lower)
  have high := le_trans (mul_le_mul_left _ (unit_monotone
    (mul_le_mul_left two (mul_le_mul_left two cut)))) height
  have rows := all_rows_of_bounds h y p C E K κ f (unit j) U H bK bκ (unit_positive _)
    route.andE₂.andE₁ bf hm high zeroOff
  have raw := coefficients g h r x y _ I p C E K κ f _ den payload hI hK hκ hf rows
  have n : Γ ⊢[PRAAx] le I (panels g (unit j) x) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) den.eqSymm) hI
  have width : Γ ⊢[PRAAx] le (pred (unit j)) (unit k) :=
    le_trans (le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive _)).eqSymm
      (le_succ_self _)) (unit_monotone hj)
  exact .andI (le_trans n (mul_le_mul_right _ width))
    (disk g (terms h r) I x d j W C E D _ route room off n raw)

#print axioms coefficients
#print axioms outer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionPrefix
