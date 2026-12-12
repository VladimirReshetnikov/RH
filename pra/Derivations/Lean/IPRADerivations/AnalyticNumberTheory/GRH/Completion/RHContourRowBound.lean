import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrimeShare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourBarrierRebase
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceStep
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinDirichletPrefix

/-! The signed weight on the mesh up to T is bounded by a fixed
multiple of T divided by the node denominator. The constant uses
only the two real coefficients of the model. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRowBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalL1 (baseBound initial_bounded)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (reciprocal)
open PrimeRemainderDyadicCutoffBound (meshFactor right_cutoff_bounds)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale integerCutoff)
open PrimeRemainderDyadicLaplaceStep (log_uniform_bound)
open PrimeRemainderMellinDirichletPrefix (panels mesh_ends_at_cutoff)
open RHContourBarrierRebase (barrier_bound)
open RHContourMellinWindow (weight logNode subst_nodeDen)
open RHContourRealShares (rows)
open RationalArgmin (denominator_positive)
open RationalIntegerNormalization (positivePart)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeSum (prefix_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def size (q : PTm n) := positivePart (numeratorOf (baseBound q))

def amount (U H : PTm n) := U*num 4+H+num 9

def constant (K κ : PTm n) := amount (size K) (size κ)

theorem big (q : PTm n) : Γ ⊢[PRAAx] bounded q (size q) one :=
  bounded_radius_mono _ _ _ _ _ (denominator_positive _) (le_refl _)
    (mul_le_mul_left _ (denominator_positive _)) (initial_bounded q)

private theorem combine (K κ f t z u r T b U H : PTm n)
    (hK : Γ ⊢[PRAAx] bounded K U one) (hκ : Γ ⊢[PRAAx] bounded κ H one)
    (hb : Γ ⊢[PRAAx] le one b) (hT : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (ht : Γ ⊢[PRAAx] bounded t (num 4) one) (hz : Γ ⊢[PRAAx] bounded z T one)
    (hu : Γ ⊢[PRAAx] bounded u one b) (hr : Γ ⊢[PRAAx] bounded r (num 8*T) b) :
    Γ ⊢[PRAAx] bounded
      (qsub (qmul u (qadd (qadd (qmul K t) (qmul (reciprocal f) z)) κ)) r)
      (amount U H*T) b := by
  refine bounded_radius_mono _ (U*num 4+T+H+num 8*T) b _ _ hb hb (mul_le_mul_right _ ?_) ?_
  · ipra_le! with [mul_le_mul_left (U*num 4+H) hT] using [amount]
  · ipra_bound_arith with [hK,hκ]

variable (g : Grid)

theorem row_of_bounds (i x p C E K κ f T U H : PTm n)
    (hK : Γ ⊢[PRAAx] bounded K U one) (hκ : Γ ⊢[PRAAx] bounded κ H one)
    (hT : Γ ⊢[PRAAx] le one T) (hE : Γ ⊢[PRAAx] le one E)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (hm : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x))
    (height : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*T))) (scalarAt g.source.horizon x))
    (hi : Γ ⊢[PRAAx] lt (nodeNum g i x) (T*nodeDen g x)) :
    Γ ⊢[PRAAx] bounded (weight g i x p C E K κ f) (amount U H*T) (nodeDen g x) := by
  let a := nodeNum g i x
  let b := nodeDen g x
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have ha : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hmesh : Γ ⊢[PRAAx] le one (meshScale g x) := by
    unfold meshScale meshFactor
    exact Common.one_le_mul _ _ (by ipra_pos) (unit_positive _)
  have cut : Γ ⊢[PRAAx] le (integerCutoff g i x) T :=
    Division.quo_lt_of_lt_mul (Common.pos_of_one_le hb) (le_congr (.eqRefl _) (mul_comm T b) hi)
  have endpt := le_congr (.eqRefl _) (mul_comm _ _) (right_cutoff_bounds (Γ := Γ) a b hb).andE₂.andE₁
  unfold weight
  rw [prefix_body_at]
  exact combine K κ f _ _ _ _ T b U H hK hκ hb hT hf (barrier_bound p a b _ E hb ha hE)
    (log_uniform_bound a b _ _ T hb hmesh ha (le_of_lt hi)) (radius_bounded _ _ hb)
    (RHContourPrimeShare.bound _ a b _ T x (le_trans hb ha) hb cut endpt hm height)

theorem before (i T x : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (offset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) (hi : Γ ⊢[PRAAx] lt i (panels g T x)) :
    Γ ⊢[PRAAx] lt (nodeNum g i x) (T*nodeDen g x) := by
  have last := mesh_ends_at_cutoff g T x hT
  unfold nodeNum
  ipra_le! with [hi,last,offset]

theorem all_rows_of_bounds (x p C E K κ f T U H : PTm n)
    (hK : Γ ⊢[PRAAx] bounded K U one) (hκ : Γ ⊢[PRAAx] bounded κ H one)
    (hT : Γ ⊢[PRAAx] le one T) (hE : Γ ⊢[PRAAx] le one E)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (hm : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x))
    (height : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*T))) (scalarAt g.source.horizon x))
    (offset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) :
    Γ ⊢[PRAAx] rows g (panels g T x) x p C E K κ f (amount U H*T) := by
  unfold rows
  ipra_enter [hi] with [hK,hκ,hT,hE,hf,hm,height,offset] using
    [panels,subst_nodeDen,subst_scalarAt,amount]
  exact row_of_bounds g (var 0) _ _ _ _ _ _ _ _ _ _ hK hκ hT hE hf hm height (before g _ _ _ hT offset hi)

theorem row (i x p C E K κ f T : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hE : Γ ⊢[PRAAx] le one E)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (hm : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x))
    (height : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*T))) (scalarAt g.source.horizon x))
    (hi : Γ ⊢[PRAAx] lt (nodeNum g i x) (T*nodeDen g x)) :
    Γ ⊢[PRAAx] bounded (weight g i x p C E K κ f) (constant K κ*T) (nodeDen g x) :=
  row_of_bounds g i x p C E K κ f T _ _ (big K) (big κ) hT hE hf hm height hi

theorem all_rows (x p C E K κ f T : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hE : Γ ⊢[PRAAx] le one E)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (hm : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x))
    (height : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*T))) (scalarAt g.source.horizon x))
    (offset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) :
    Γ ⊢[PRAAx] rows g (panels g T x) x p C E K κ f (constant K κ*T) :=
  all_rows_of_bounds g x p C E K κ f T _ _ (big K) (big κ) hT hE hf hm height offset

#print axioms row_of_bounds
#print axioms all_rows_of_bounds
#print axioms big
#print axioms row
#print axioms all_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRowBound
