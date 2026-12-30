import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussInput
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedBoxPairing
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianNamedPiScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedScaleEscape
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat

/-! # Signed Gaussian reciprocal at the original point

All L entries use the same scalar √(2π/√d)/(2P). The caller
supplies the support test E and a pairing Q on two supported
points. No change of basis is required here. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumUnmovedSeries

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (word subst_word subst_size)
open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianNameReciprocal (apart subst_apart)
open GaussianNamedAxisAction (address)
open GaussianNamedPiScale (nameF data bound)
open GaussianSignedShell (invertible)
open GaussianSignedBoxSeries (base cutoff family subst_base)
open GaussianSignedBoxPairing (table)
open TerminalVacuumQuadraticGaussGrid (observations readAt)
open TerminalVacuumQuadraticGaussInput (factor subst_factor factor_positive input subst_input shell_vector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def params (L P d y e : PTm n) :=
  pairT (pairT L P) (pairT d (pairT y e))

def datum (L P d y r w : PTm n) :=
  GaussianNamedVectorScale.data (input L P d r w) y

def limit (L P d h y : PTm n) :=
  GaussianNamedVectorScale.limit nameF h y (factor L P d)

def request (E : PTm 3) : PTm 3 :=
  let L := fstT (fstT (var 2))
  let P := sndT (fstT (var 2))
  let d := fstT (sndT (var 2))
  let y := fstT (sndT (sndT (var 2)))
  datum L P d y (var 1) (word E (L*phi P) (var 1) (var 2) (var 0))

def coords := GaussianNamedVectorScale.nameF observations nameF readAt

def series (E Q : PTm 3) :=
  GaussianSignedBoxSeries.nameF E (table E Q) coords address (request E)

def args (L P d e : PTm n) :=
  let y := data two (two*P) d
  let h := bound two (two*P) d
  GaussianSignedShell.data (base (L*phi P) (L*phi P) (params L P d y e) (limit L P d h y))

ipra_subst params
ipra_subst datum [GaussianNamedVectorScale.subst_data,subst_input]
ipra_subst limit [GaussianNamedVectorScale.subst_limit,subst_factor]

theorem request_at (E : PTm 3) (t r L P d y e : PTm n) :
    Γ ⊢[PRAAx] inst3 (request E) t r (params L P d y e) ≐
      datum L P d y r (word E (L*phi P) r (params L P d y e) t) := by
  ipra_eval [request,params,subst_datum,subst_word,phi,subst_ap2]

theorem vectors (E : PTm 3) (L P d h y e : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hy : Γ ⊢[PRAAx] pointCN nameF y) (ha : Γ ⊢[PRAAx] apart nameF h y) :
    Γ ⊢[PRAAx] family E coords address (request E) (L*phi P) (L*phi P)
      (params L P d y e) (limit L P d h y) := by
  unfold family GaussianSignedBoxSeries.entries
  ipra_enter [ht] with [hP,hd,class7,hy,ha] using [subst_size,subst_base,subst_limit,
    subst_params,GaussianEnergyShell.subst_vector,subst_inst3,phi,rem,subst_ap2,PTm.subst_num,
    Fermat.subst_prime,subst_pointCN,subst_apart]
  ipra_rw [request_at] using [GaussianEnergyShell.subst_vector]
  refine GaussianNamedVectorScale.transport observations nameF readAt _ _ _ _ _ _ _ _
    hy ha (factor_positive _ _ _) (cutoff _ _ _ _) ?_
  exact shell_vector E _ _ _ _ _ _ _ hP hd class7
    (le_trans (GaussianNamedVectorScale.earlier_cut nameF _ _ _ _) (cutoff _ _ _ _)) ht

theorem reciprocal (E Q : PTm 3) (L P d e : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] invertible (series E Q) (args L P d e) := by
  have c := GaussianNamedPiScale.certified two (two*P) d Common.one_le_two
    (Common.one_le_two_mul P hP) (le_trans Common.one_le_two hd.andE₁)
  exact GaussianSignedBoxSeries.inverse E (table E Q) coords address (request E) _ _ _ _
    (GaussianNamedVectorScale.limit_positive nameF _ _ _ (factor_positive L P d))
    (vectors E L P d _ _ e hP hd class7 c.andE₁ c.andE₂.andE₁)

theorem reciprocal_closed (E Q : PTm 3) :
    let L : PTm 4 := var 0
    let P : PTm 4 := var 1
    let d : PTm 4 := var 2
    let e : PTm 4 := var 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (le one P ⋏ Primes.prime d ⋏ (rem d (num 8) ≐ num 7) ⟶
        invertible (series E Q) (args L P d e)) := by
  refine closeUniv 4 (.impI ?_)
  ipra_branch inputs
  ipra_rcases inputs as ⟨hP,hd,class7⟩
  exact reciprocal E Q _ _ _ _ hP hd class7

#print axioms request_at
#print axioms vectors
#print axioms reciprocal
#print axioms reciprocal_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumUnmovedSeries
