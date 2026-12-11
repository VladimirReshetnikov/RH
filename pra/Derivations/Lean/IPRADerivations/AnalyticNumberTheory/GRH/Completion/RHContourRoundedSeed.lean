import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInnerVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourLaplaceSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSeedTransfer

/-! A finite rectangular mesh suffices to start continuation. Only
the unweighted comparison at those vertices needs the determinant
and Mellin estimates. All rounding costs use the weighted caps. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRoundedSeed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open AgreementChainModel (centreApart)
open ChartDictionaryAffine (centreCap)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalHorner (qadd qmul qzero evaluate qadd_canonical canonical)
open GaussianRationalMetric (bounded distanceBounded qsub_canonical)
open GaussianRationalReciprocal (qone reciprocal bound_congr)
open ModelGermWeighted (weightedSum)
open QuadraticRightBoxGrid (centeredVertex)
open RHContourChartPoles (pole)
open RHContourInnerVertex (column row vertex offset inside)
open RHContourLaplaceSeed (denominator at_right)
open RHContourSeed (seed)
open RHContourSeedTransfer (resolution at_offset)
open RHContourShiftedSeed (rightCentre)
open RHContourThreeSides (base)
open RHContourWindowWeight (cost right_cap)
open WeightedContourNode (residue chartModel windowTable window_table_length)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (polyTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (J H Pw K C E κ f Ru Rt p z : PTm n) :=
  distanceBounded (chartModel K (pole J C E) κ f (chartOrigin J) Ru Rt z)
    (evaluate Pw z) one (denominator J H f (succ p))

def onColumn (J b H Pw K C E κ f Ru Rt p a : PTm n) : Fm PTm n :=
  .all (le (var 0) (two*Syn.shift b) ⟶
    sample (Syn.shift J) (Syn.shift H) (Syn.shift Pw) (Syn.shift K) (Syn.shift C) (Syn.shift E)
      (Syn.shift κ) (Syn.shift f) (Syn.shift Ru) (Syn.shift Rt) (Syn.shift p)
      (centeredVertex (Syn.shift J) (Syn.shift b) one (Syn.shift a) (var 0)))

def vertices (J b H Pw K C E κ f Ru Rt p : PTm n) : Fm PTm n :=
  .all (le (two*Syn.shift b) (var 0) ⟶ le (var 0) (num 3*Syn.shift b) ⟶
    onColumn (Syn.shift J) (Syn.shift b) (Syn.shift H) (Syn.shift Pw) (Syn.shift K)
      (Syn.shift C) (Syn.shift E) (Syn.shift κ) (Syn.shift f) (Syn.shift Ru)
      (Syn.shift Rt) (Syn.shift p) (var 0))

ipra_subst sample [pole]
ipra_subst onColumn [Syn.shift_subst,Syn.subst_shift,ChangedLevelGridMesh.subst_centeredVertex]
ipra_subst vertices [Syn.shift_subst,Syn.subst_shift]

theorem sample_at (J b H Pw K C E κ f Ru Rt p a j : PTm n)
    (h : Γ ⊢[PRAAx] vertices J b H Pw K C E κ f Ru Rt p)
    (lo : Γ ⊢[PRAAx] le (two*b) a) (hi : Γ ⊢[PRAAx] le a (num 3*b))
    (vert : Γ ⊢[PRAAx] le j (two*b)) :
    Γ ⊢[PRAAx] sample J H Pw K C E κ f Ru Rt p (centeredVertex J b one a j) := by
  ipra_specialize h at a as col with [lo,hi] using [vertices]
  ipra_elim col at j with [vert] using [onColumn,ChangedLevelGridMesh.subst_centeredVertex]

private theorem congr (J H Pw K C E κ f Ru Rt p z w : PTm n) (e : Γ ⊢[PRAAx] z ≐ w)
    (h : Γ ⊢[PRAAx] sample J H Pw K C E κ f Ru Rt p z) :
    Γ ⊢[PRAAx] sample J H Pw K C E κ f Ru Rt p w := by
  ipra_rw [← e]
  exact h

private theorem normalize_offset (v F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hv : Γ ⊢[PRAAx] bounded v one (num 16*F)) :
    Γ ⊢[PRAAx] bounded (qadd v qzero) one (num 16*F) := by
  have hD : Γ ⊢[PRAAx] le one (num 16*F) := by ipra_pos with [hF]
  have hz : Γ ⊢[PRAAx] bounded qzero zero (num 16*F) :=
    bounded_radius_mono _ zero one _ _ (le_refl _) hD (by ipra_le!) (by ipra_bound_arith)
  exact bound_congr (.eqRefl _) (add_zero _) (.eqRefl _) (MetricTactics.bounded_sum_same hD hv hz)

private theorem unnormalize (P c K rb κ f r0 Ru Rt p v : PTm n)
    (h : Γ ⊢[PRAAx] distanceBounded (evaluate P (qadd c (qadd v qzero)))
      (weightedSum K rb κ f r0 Ru Rt (qadd c (qadd v qzero))) one (unit (succ p))) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P (qadd c v))
      (weightedSum K rb κ f r0 Ru Rt (qadd c v)) one (unit (succ p)) := by
  have e : Γ ⊢[PRAAx] qadd c v ≐ qadd c (qadd v qzero) := by ipra_gauss_eq
  ipra_rw [e]
  exact h

theorem at_point (J H S Pw d K C E κ f Ru Rt B M L b p v : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (window : Γ ⊢[PRAAx] centreCap Pw (rightCentre J S) one (two*S) B one)
    (far : Γ ⊢[PRAAx] centreApart (pole J C E) Ru Rt (rightCentre J S) one S)
    (res : Γ ⊢[PRAAx] bounded (residue K (pole J C E) f (chartOrigin J)) M one)
    (cap : Γ ⊢[PRAAx] centreCap (polyTable K (pole J C E) κ f (chartOrigin J))
      (rightCentre J S) one (two*S) L one)
    (mesh : Γ ⊢[PRAAx] le (resolution S (B*cost J H f (chartOrigin J)) Ru Rt M L p) b)
    (points : Γ ⊢[PRAAx] vertices J b H Pw K C E κ f Ru Rt p)
    (hv : Γ ⊢[PRAAx] bounded v one (num 16*S)) :
    let z := qadd (rightCentre J S) v
    Γ ⊢[PRAAx] distanceBounded (evaluate (windowTable Pw d f (chartOrigin J)) z)
      (weightedSum K (pole J C E) κ f (chartOrigin J) Ru Rt z) one (unit (succ p)) := by
  intro z
  let u := qadd v qzero
  let w := offset J b S u
  have hu := normalize_offset v S hS hv
  ipra_rcases inside J b S u hS (le_trans (le_add_right _ _) mesh) hu as ⟨lo,hi,vert,eq,hw,step⟩
  have read := sample_at J b H Pw K C E κ f Ru Rt p _ _ points lo hi vert
  have approx := congr J H Pw K C E κ f Ru Rt p _ _ eq.eqSymm read
  have atW := at_right J H S Pw d K C E κ f Ru Rt (succ p) w hS hE hC hf hP hw approx
  have major := right_cap J H S Pw d f (chartOrigin J) B hS hP window
  exact unnormalize _ _ _ _ _ _ _ _ _ p v
    (at_offset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u w hS mesh
      (window_table_length _ _ _ _) major far res cap (qadd_canonical _ _) (qsub_canonical _ _) hu hw step atW)

theorem seed_of_vertices (J H S Pw d K C E κ f Ru Rt B M L b p : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (window : Γ ⊢[PRAAx] centreCap Pw (rightCentre J S) one (two*S) B one)
    (far : Γ ⊢[PRAAx] centreApart (pole J C E) Ru Rt (rightCentre J S) one S)
    (res : Γ ⊢[PRAAx] bounded (residue K (pole J C E) f (chartOrigin J)) M one)
    (cap : Γ ⊢[PRAAx] centreCap (polyTable K (pole J C E) κ f (chartOrigin J))
      (rightCentre J S) one (two*S) L one)
    (mesh : Γ ⊢[PRAAx] le (resolution S (B*cost J H f (chartOrigin J)) Ru Rt M L p) b)
    (points : Γ ⊢[PRAAx] vertices J b H Pw K C E κ f Ru Rt p) :
    Γ ⊢[PRAAx] seed (windowTable Pw d f (chartOrigin J)) K (pole J C E) κ f
      (chartOrigin J) Ru Rt (rightCentre J S) S p := by
  unfold seed
  ipra_enter [hv] with [hS,hE,hC,hf,hP,window,far,res,cap,mesh,points] using [pole,rightCentre,base]
  exact at_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS hE hC hf hP window far res cap mesh points hv

#print axioms sample_at
#print axioms at_point
#print axioms seed_of_vertices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRoundedSeed
