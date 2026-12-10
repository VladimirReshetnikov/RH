import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothCofinal
import IPRADerivations.Core.BinderTactics

/-! Sample the checked cofinal original zeroth moment by a single
primitive-recursive program. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothFiniteName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (subst_unit unit)
open GaussianGammaRealValues (axisF axis_sample_at axis_regular)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open PrimeRemainderCenteredName (cube nodeNameData subst_cube)
open PrimeRemainderRealMean (subst_collar_scale)
open PrimeRemainderZerothCenteredEuler (finiteTransform)
open PrimeRemainderZerothCofinal (plan computed_first_node)
open RationalGaussianRealPart (embed_congr)
open SignedGammaWindowSelection (Grid)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private def modulus (x : PTm n) : PTm n := fstT (fstT x)
private def twist (x : PTm n) : PTm n := sndT (fstT x)
private def collar (x : PTm n) : PTm n := fstT (sndT x)
private def scale (x : PTm n) : PTm n := fstT (sndT (sndT x))

ipra_subst modulus [subst_fstT]
ipra_subst twist [subst_fstT,subst_sndT]
ipra_subst collar [subst_fstT,subst_sndT]
ipra_subst scale [subst_fstT,subst_sndT]

private theorem subst_center_source (σ : Fin n → PTm m) (q d : PTm n) :
    (PrimeRemainderCenterName.source q d).subst σ =
      PrimeRemainderCenterName.source (Syn.subst σ q) (Syn.subst σ d) := by
  simp [PrimeRemainderCenterName.source, par, gcd, one, -subst_sim₁]

private theorem subst_mean_source (σ : Fin n → PTm m) (q d J b g : PTm n) :
    (PrimeRemainderRealMeanName.source q d J b g).subst σ =
      PrimeRemainderRealMeanName.source (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J)
        (Syn.subst σ b) (Syn.subst σ g) := by
  simp [PrimeRemainderRealMeanName.source, subst_center_source, subst_collar_scale, one]

def source (x : PTm n) : Fm PTm n :=
  le one (scale x) ⋏ PrimeRemainderRealMeanName.source (modulus x) (twist x) (collar x) (cube (scale x)) one

ipra_subst source [subst_le,subst_scale,subst_modulus,subst_twist,subst_collar,subst_cube,subst_mean_source,
  Fm.subst_and,one,PTm.subst_succ,PTm.subst_zero]

def eulerData (x : PTm n) : PTm n := nodeNameData (modulus x) (twist x) (collar x) (scale x) one

ipra_subst eulerData [nodeNameData,GaussianFastValueCut.subst_nameData,PrimeRemainderCenteredName.subst_loss,
  PrimeRemainderCenteredName.subst_nodeData,subst_modulus,subst_twist,subst_collar,subst_scale,one,PTm.subst_succ,PTm.subst_zero]

def working (r : PTm n) : PTm n := succ (succ r)
def outputIndex (r : PTm n) : PTm n := succ (succ (working r))

ipra_subst working [PTm.subst_succ]
ipra_subst outputIndex [subst_working,PTm.subst_succ]

private def grid (a : PTm 1) : Grid :=
  ⟨a,zero,zero,zero,zero,zero,zero,zero,zero,zero,zero,zero⟩

private def packedBody : PTm 1 :=
  let y := var 0
  let x := sndT y
  let Q := plan (grid (scale x)) (modulus x) (twist x) (collar x) (working (fstT y)) zero zero zero
  finiteTransform Q.moment y

private def packedF : PR 1 := PTm.toPR packedBody

def nameF : PR 2 := PTm.toPR (ap1 packedF (pairT (var 0) (var 1)))

def eulerF : PR 2 := axisF PrimeRemainderCenteredEulerName.nameF

private def law (y r x : PTm n) : Fm PTm n :=
  source x ⟶ distanceBounded (ap1 packedF y) (ap2 eulerF (outputIndex r) (eulerData x)) one (unit (working r))

ipra_subst law [subst_source,subst_distanceBounded,subst_ap1,subst_ap2,subst_outputIndex,subst_eulerData,
  subst_working,subst_unit,one,PTm.subst_succ,PTm.subst_zero]

private theorem packed_law :
    ([] : List (Fm PTm 1)) ⊢[PRAAx] law (var 0) (fstT (var 0)) (sndT (var 0)) := by
  unfold law
  ipra_enter [valid]
  let y : PTm 1 := var 0
  let x := sndT y
  let r := fstT y
  let Q := plan (grid (scale x)) (modulus x) (twist x) (collar x) (working r) zero zero zero
  have h := computed_first_node (grid (scale x)) (modulus x) (twist x) (collar x)
    (working r) zero zero zero valid.andE₁ valid.andE₂
  have read : [source x] ⊢[PRAAx] ap1 packedF y ≐ packedBody :=
    (show Syn.subst ![y] packedBody = packedBody by
      rw [show (![y] : Fin 1 → PTm 1) = var from funext fun i => by fin_cases i; rfl, Syn.subst_id]) ▸
      toPR_eq packedBody ![y]
  have right := (embed_congr (congrFst (congrAp2 PrimeRemainderCenteredEulerName.nameF
    (add_zero (outputIndex r)) (.eqRefl (eulerData x))))).eqTrans
    (axis_sample_at (Γ := [source x]) PrimeRemainderCenteredEulerName.nameF (outputIndex r) (eulerData x)).eqSymm
  exact distance_congr read.eqSymm right (.eqRefl _) (.eqRefl _) h.andE₂.andE₂.andE₂

private theorem sample_at (r x : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF r x ≐ ap1 packedF (pairT r x) := by
  ipra_eval [nameF]

/-- An actual scheduled finite moment is a dyadic approximation to
the real-axis Euler name, with both clocks read from the input. -/
theorem sample_against_euler (r x : PTm n) (h : Γ ⊢[PRAAx] source x) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF r x) (ap2 eulerF (outputIndex r) (eulerData x))
      one (unit (working r)) := by
  let y := pairT r x
  have raw : Γ ⊢[PRAAx] law y (fstT y) (sndT y) := by
    simpa only [subst_law,subst_fstT,subst_sndT,Syn.subst_var] using
      (packed_law.subst (fun _ : Fin 1 => y)).weaken (List.nil_subset Γ)
  have transport : Γ ⊢[PRAAx] law y r x := by
    ipra_eqSubsts (law (var 0) (var 1) (var 2) : Fm PTm 3) with [.eqRefl y, fst_pair r x, snd_pair r x] from raw
  exact distance_congr (sample_at r x).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (.impE transport h)

theorem euler_reference_regular (x : PTm n) (h : Γ ⊢[PRAAx] source x) :
    Γ ⊢[PRAAx] pointCN eulerF (eulerData x) :=
  axis_regular _ _ (PrimeRemainderCenteredEulerName.point_node_name _ _ _ _ _ h.andE₁ h.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothFiniteName
