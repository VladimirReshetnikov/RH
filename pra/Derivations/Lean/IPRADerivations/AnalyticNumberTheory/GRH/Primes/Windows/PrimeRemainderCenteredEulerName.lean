import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenteredName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerMeanName

/-! Substitute the complete Euler mean in the original centered
divided difference at every positive cubic-mesh node in the collar. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredEulerName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN shift_pointCN)
open GaussianFastValueCut (exponent name_at recode_distance_bound regularity_budget subst_nameData)
open GaussianNameEquivalence (crossEquivalent cross_at point_at shift_crossEquivalent)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderCenteredName
  (cube loss nodeData nodeNameData raw_node_at subst_cube subst_loss subst_nodeData)
open PrimeRemainderCenteredTransform (distance_at_positive_node rateAt transform subst_rateAt subst_transform)
open PrimeRemainderRealMeanName (source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawNode (s q d J a g : PTm n) : PTm n :=
  transform (ap2 PrimeRemainderEulerMeanName.nameF s (PrimeRemainderRealMeanName.data q d J (cube a) g))
    (ap2 PrimeRemainderCenterName.nameF s (PrimeRemainderCenterName.data q d J)) (rateAt a g)

ipra_subst rawNode [PrimeRemainderRealMeanName.subst_data,PrimeRemainderCenterName.subst_data]

private def packed (s x : PTm n) : PTm n :=
  let qd := fstT x
  let rest := sndT x
  let ag := sndT rest
  rawNode s (fstT qd) (sndT qd) (fstT rest) (fstT ag) (sndT ag)

ipra_subst packed

def rawF : PR 2 := PTm.toPR (packed (var 0) (var 1))

def nameF : PR 2 := GaussianFastValueCut.nameF rawF

theorem raw_node_at (s q d J a g : PTm n) :
    Γ ⊢[PRAAx] ap2 rawF s (nodeData q d J a g) ≐ rawNode s q d J a g := by
  let x := nodeData q d J a g
  have run : Γ ⊢[PRAAx] ap2 rawF s x ≐ packed s x := by
    simpa only [rawF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have left : Γ ⊢[PRAAx] fstT x ≐ pairT q d := fst_pair _ _
  have right : Γ ⊢[PRAAx] sndT x ≐ pairT J (pairT a g) := snd_pair _ _
  have ag := (congrSnd right).eqTrans (snd_pair (Γ := Γ) J (pairT a g))
  refine run.eqTrans ?_
  unfold packed
  ipra_congr (rawNode (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl s,(congrFst left).eqTrans (fst_pair q d),(congrSnd left).eqTrans (snd_pair q d),
      (congrFst right).eqTrans (fst_pair J _),(congrFst ag).eqTrans (fst_pair a g),
      (congrSnd ag).eqTrans (snd_pair a g)] using [subst_rawNode]

private theorem normalized_distance (f h : PR 2) (s t q d J a g M N : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hc : Γ ⊢[PRAAx] pointCN PrimeRemainderCenterName.nameF (PrimeRemainderCenterName.data q d J)) :
    let L := loss a
    let x := nodeData q d J a g
    let S := exponent L s
    let T := exponent L t
    let X := PrimeRemainderCenterName.data q d J
    (Γ ⊢[PRAAx] distanceBounded M N (unit S+unit T) (unit S*unit T)) →
    (Γ ⊢[PRAAx] ap2 f S x ≐ transform M (ap2 PrimeRemainderCenterName.nameF S X) (rateAt a g)) →
    (Γ ⊢[PRAAx] ap2 h T x ≐ transform N (ap2 PrimeRemainderCenterName.nameF T X) (rateAt a g)) →
    (Γ ⊢[PRAAx] distanceBounded (ap2 (GaussianFastValueCut.nameF f) s (nodeNameData q d J a g))
      (ap2 (GaussianFastValueCut.nameF h) t (nodeNameData q d J a g)) (unit s+unit t) (unit s*unit t)) := by
  intro L x S T X mean left right
  have hRaw : Γ ⊢[PRAAx] le one (unit S*unit T) := positive_product _ _ (unit_positive S) (unit_positive T)
  have hOut : Γ ⊢[PRAAx] le one (unit s*unit t) := positive_product _ _ (unit_positive s) (unit_positive t)
  have near := distance_at_positive_node ha hg hRaw mean (point_at _ X S T hc)
  have radiusEq : Γ ⊢[PRAAx] pw a (num 3)*(unit S+unit T+(unit S+unit T)) ≐ L*(unit S+unit T) := by
    dsimp only [L,loss,cube]
    ipra_ring
  have actual := distance_congr left.eqSymm right.eqSymm radiusEq (.eqRefl _) near
  have recoded := recode_distance_bound _ _ _ _ hRaw actual
  exact distance_congr (name_at f L x s).eqSymm (name_at h L x t).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hRaw hOut (regularity_budget L s t) recoded)

theorem point_node_name (q d J a g : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (h : Γ ⊢[PRAAx] source q d J (cube a) g) :
    Γ ⊢[PRAAx] pointCN nameF (nodeNameData q d J a g) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  let S := exponent (loss (sh a)) s
  let T := exponent (loss (sh a)) t
  have mean : Δ ⊢[PRAAx] pointCN PrimeRemainderEulerMeanName.nameF
      (PrimeRemainderRealMeanName.data (sh q) (sh d) (sh J) (cube (sh a)) (sh g)) := by
    simpa only [Δ,sh,Syn.shift,PrimeRemainderRealMeanName.subst_data,subst_cube] using
      shift_pointCN (shift_pointCN (PrimeRemainderEulerMeanName.name_pointCN q d J (cube a) g h))
  have cn : Δ ⊢[PRAAx] pointCN PrimeRemainderCenterName.nameF (PrimeRemainderCenterName.data (sh q) (sh d) (sh J)) := by
    simpa only [Δ,sh,Syn.shift,PrimeRemainderCenterName.subst_data] using
      shift_pointCN (shift_pointCN (PrimeRemainderCenterName.name_pointCN q d J h.andE₁))
  have hg : Γ ⊢[PRAAx] le one g := h.andE₂.andE₂.andE₁
  have close := normalized_distance rawF rawF s t (sh q) (sh d) (sh J) (sh a) (sh g) _ _
    (Order.shift_one_le (Order.shift_one_le ha)) (Order.shift_one_le (Order.shift_one_le hg)) cn
    (point_at _ _ S T mean) (raw_node_at S _ _ _ _ _) (raw_node_at T _ _ _ _ _)
  refine .allI (.allI ?_)
  simpa only [pointCN,nameF,s,t,sh,Syn.shift,nodeNameData,subst_nameData,subst_loss,subst_nodeData,Δ,
    GaussianEuclideanPointDistance.unit,GaussianCoefficientNameBounds.unit] using close

/-- On each original positive cubic node, the independently sampled
Euler and Taylor-centered names represent the same value. -/
theorem equivalent_at_node (q d J a g : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (h : Γ ⊢[PRAAx] source q d J (cube a) g) :
    Γ ⊢[PRAAx] crossEquivalent nameF PrimeRemainderCenteredName.nameF
      (nodeNameData q d J a g) (nodeNameData q d J a g) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  let S := exponent (loss (sh a)) s
  let T := exponent (loss (sh a)) t
  let x := PrimeRemainderRealMeanName.data (sh q) (sh d) (sh J) (cube (sh a)) (sh g)
  have mean : Δ ⊢[PRAAx] crossEquivalent PrimeRemainderEulerMeanName.nameF PrimeRemainderRealMeanName.nameF x x := by
    simpa only [Δ,x,sh,Syn.shift,PrimeRemainderRealMeanName.subst_data,subst_cube] using
      shift_crossEquivalent (shift_crossEquivalent (PrimeRemainderEulerMeanName.equivalent_to_original q d J (cube a) g h))
  have cn : Δ ⊢[PRAAx] pointCN PrimeRemainderCenterName.nameF (PrimeRemainderCenterName.data (sh q) (sh d) (sh J)) := by
    simpa only [Δ,sh,Syn.shift,PrimeRemainderCenterName.subst_data] using
      shift_pointCN (shift_pointCN (PrimeRemainderCenterName.name_pointCN q d J h.andE₁))
  have hg : Γ ⊢[PRAAx] le one g := h.andE₂.andE₂.andE₁
  have close := normalized_distance rawF PrimeRemainderCenteredName.rawF s t (sh q) (sh d) (sh J) (sh a) (sh g) _ _
    (Order.shift_one_le (Order.shift_one_le ha)) (Order.shift_one_le (Order.shift_one_le hg)) cn
    (cross_at _ _ x x S T mean) (raw_node_at S _ _ _ _ _) (PrimeRemainderCenteredName.raw_node_at T _ _ _ _ _)
  refine .allI (.allI ?_)
  simpa only [crossEquivalent,nameF,PrimeRemainderCenteredName.nameF,s,t,sh,Syn.shift,nodeNameData,
    subst_nameData,subst_loss,subst_nodeData,Δ] using close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredEulerName
