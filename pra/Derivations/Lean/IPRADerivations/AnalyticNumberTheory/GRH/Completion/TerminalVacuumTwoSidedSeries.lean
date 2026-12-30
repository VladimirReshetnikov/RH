import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussAction
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedBoxSeries
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedScalarMatrix

/-! # Signed Gaussian reciprocal for the two-sided action

The support and sign programs can use an auxiliary arithmetic
parameter e independently of the matrix tables. The hypothesis
on the matrices is local to each phase and each of the three factors. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTwoSidedSeries

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (word subst_word subst_size)
open GaussianNamedAxisOperator (Op)
open GaussianNamedAxisAction (address)
open GaussianNamedTwoSidedAction (valid subst_valid bundle)
open GaussianSignedShell (data invertible)
open GaussianSignedBoxSeries (base cutoff family subst_base)
open TerminalVacuumQuadraticGaussAction (nameF limit subst_limit limit_positive datum subst_datum shell_vector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def params (R C P d y e : PTm n) :=
  pairT (pairT (pairT R C) (pairT P d)) (pairT y e)

def request (E : PTm 3) : PTm 3 :=
  let p := fstT (var 2)
  let R := fstT (fstT p)
  let C := sndT (fstT p)
  let P := fstT (sndT p)
  let d := sndT (sndT p)
  let y := fstT (sndT (var 2))
  datum R C P d y (var 1) (word E (R*C*phi P) (var 1) (var 2) (var 0))

def series (E S : PTm 3) (s l q : Op) :=
  GaussianSignedBoxSeries.nameF E S (nameF s l q) address (request E)

def args (s l q : Op) (R C P d y z e : PTm n) :=
  data (base (R*C*phi P) (R*C*phi P) (params R C P d y e) (limit s l q R C P d z))

ipra_subst params

theorem request_at (E : PTm 3) (t r R C P d y e : PTm n) :
    Γ ⊢[PRAAx] inst3 (request E) t r (params R C P d y e) ≐
      datum R C P d y r (word E (R*C*phi P) r (params R C P d y e) t) := by
  ipra_eval [request,params,subst_datum,subst_word,phi,subst_ap2]

theorem vectors (E : PTm 3) (s l q : Op) (R C P d y z e : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (ok : Γ ⊢[PRAAx] valid s l q R C (phi P) y z) :
    Γ ⊢[PRAAx] family E (nameF s l q) address (request E) (R*C*phi P) (R*C*phi P)
      (params R C P d y e) (limit s l q R C P d z) := by
  unfold family GaussianSignedBoxSeries.entries
  ipra_enter [ht] with [hP,hd,class7,ok] using [subst_size,subst_base,subst_limit,
    subst_params,GaussianEnergyShell.subst_vector,subst_inst3,phi,rem,subst_ap2,PTm.subst_num,
    Fermat.subst_prime,subst_valid]
  ipra_rw [request_at] using [GaussianEnergyShell.subst_vector]
  exact shell_vector E s l q _ _ _ _ _ _ _ _ _ _ hP hd class7 ok (cutoff _ _ _ _) ht

theorem reciprocal (E S : PTm 3) (s l q : Op) (R C P d y z e : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (ok : Γ ⊢[PRAAx] valid s l q R C (phi P) y z) :
    Γ ⊢[PRAAx] invertible (series E S s l q) (args s l q R C P d y z e) :=
  GaussianSignedBoxSeries.inverse E S (nameF s l q) address (request E) (R*C*phi P) (R*C*phi P)
    (params R C P d y e) (limit s l q R C P d z) (limit_positive s l q R C P d z)
    (vectors E s l q R C P d y z e hP hd class7 ok)

theorem reciprocal_closed (E S : PTm 3) (s l q : Op) :
    let R : PTm 7 := var 0
    let C : PTm 7 := var 1
    let P : PTm 7 := var 2
    let d : PTm 7 := var 3
    let y : PTm 7 := var 4
    let z : PTm 7 := var 5
    let e : PTm 7 := var 6
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
      (le one P ⋏ Primes.prime d ⋏ (rem d (num 8) ≐ num 7) ⋏ valid s l q R C (phi P) y z ⟶
        invertible (series E S s l q) (args s l q R C P d y z e)) := by
  refine closeUniv 7 (.impI ?_)
  ipra_branch inputs
  ipra_rcases inputs as ⟨hP,hd,class7,ok⟩
  exact reciprocal E S s l q _ _ _ _ _ _ _ hP hd class7 ok

/-- A common nonzero scalar needs no matrix inverse certificate. -/
theorem scaled_reciprocal (E S : PTm 3) (f : PR 2) (l q : Op)
    (R C P d h x y z p v e : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hx : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f x)
    (ha : Γ ⊢[PRAAx] GaussianNameReciprocal.apart f h x)
    (hl : Γ ⊢[PRAAx] GaussianNamedAxisOperator.ready l (phi P) R y z)
    (hq : Γ ⊢[PRAAx] GaussianNamedAxisOperator.ready q (phi P) C p v) :
    let s := GaussianNamedScalarMatrix.operator f (GaussianNameReciprocal.nameF f)
    let a := GaussianNamedScalarMatrix.table (phi P) x
    let b := GaussianNamedScalarMatrix.table (phi P) (GaussianNameReciprocal.nameData h x)
    Γ ⊢[PRAAx] invertible (series E S s l q)
      (args s l q R C P d (bundle a y p) (bundle b z v) e) :=
  reciprocal E S _ l q R C P d _ _ e hP hd class7
    (GaussianNamedTwoSidedAction.assemble _ _ _ R C (phi P) _ _ y z p v
      (GaussianNamedScalarMatrix.of_apart f (phi P) h x hx ha) hl hq)

#print axioms request_at
#print axioms vectors
#print axioms reciprocal
#print axioms reciprocal_closed
#print axioms scaled_reciprocal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTwoSidedSeries
