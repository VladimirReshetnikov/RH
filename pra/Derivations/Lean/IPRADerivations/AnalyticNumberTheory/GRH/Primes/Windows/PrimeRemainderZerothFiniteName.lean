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
open PrimeRemainderPrincipalRealLogDerivative (collarScale)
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
  simp only [PrimeRemainderCenterName.source,Fm.subst_and,subst_le,AnalyticNumberTheory.Fermat.subst_prime,
    Fm.subst_eq,subst_ex2,subst_ap1,one,PTm.subst_succ,PTm.subst_zero,par,gcd]

private theorem subst_mean_source (σ : Fin n → PTm m) (q d J b g : PTm n) :
    (PrimeRemainderRealMeanName.source q d J b g).subst σ =
      PrimeRemainderRealMeanName.source (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J)
        (Syn.subst σ b) (Syn.subst σ g) := by
  simp only [PrimeRemainderRealMeanName.source,subst_center_source,Fm.subst_and,subst_le,subst_collar_scale,
    one,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,PTm.subst_add,PTm.subst_num]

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
  have args : (![y] : Fin 1 → PTm 1) = fun i => var i := by
    funext i
    fin_cases i
    rfl
  let Δ : List (Fm PTm 1) := [source x]
  have read : Δ ⊢[PRAAx] ap1 packedF y ≐ finiteTransform Q.moment y := by
    change Δ ⊢[PRAAx] ap1 packedF y ≐ packedBody
    have id : Syn.subst ![y] packedBody = packedBody := by rw [args,Syn.subst_id]
    exact id ▸ toPR_eq packedBody ![y]
  have stage : Δ ⊢[PRAAx] Q.namePrecision ≐ outputIndex r := add_zero _
  have right := (embed_congr (congrFst (congrAp2 PrimeRemainderCenteredEulerName.nameF stage (.eqRefl (eulerData x))))).eqTrans
    (axis_sample_at (Γ := Δ) PrimeRemainderCenteredEulerName.nameF (outputIndex r) (eulerData x)).eqSymm
  exact distance_congr read.eqSymm right (.eqRefl _) (.eqRefl _) h.andE₂.andE₂.andE₂

private theorem sample_at (r x : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF r x ≐ ap1 packedF (pairT r x) := by
  simpa only [nameF,ap2,subst_ap1,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
    toPR_eq (Γ := Γ) (ap1 packedF (pairT (var 0) (var 1)) : PTm 2) ![r,x]

/-- An actual scheduled finite moment is a dyadic approximation to
the real-axis Euler name, with both clocks read from the input. -/
theorem sample_against_euler (r x : PTm n) (h : Γ ⊢[PRAAx] source x) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF r x) (ap2 eulerF (outputIndex r) (eulerData x))
      one (unit (working r)) := by
  let y := pairT r x
  have raw : Γ ⊢[PRAAx] law y (fstT y) (sndT y) := by
    have got := (packed_law.subst (fun _ : Fin 1 => y)).weaken (List.nil_subset Γ)
    simpa only [subst_law,subst_fstT,subst_sndT,Syn.subst_var] using got
  have transport : Γ ⊢[PRAAx] law y r x := by
    have th := Prf.eqSubst (Γ := Γ) (Ax := PRAAx) (law (var 0) (var 1) (var 2) : Fm PTm 3)
      ![y,fstT y,sndT y] ![y,r,x]
      (fun i => by fin_cases i; exact .eqRefl y; exact fst_pair r x; exact snd_pair r x)
      (by simpa only [subst_law,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using raw)
    simpa only [subst_law,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using th
  exact distance_congr (sample_at r x).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (.impE transport h)

theorem euler_reference_regular (x : PTm n) (h : Γ ⊢[PRAAx] source x) :
    Γ ⊢[PRAAx] pointCN eulerF (eulerData x) :=
  axis_regular _ _ (PrimeRemainderCenteredEulerName.point_node_name _ _ _ _ _ h.andE₁ h.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothFiniteName
