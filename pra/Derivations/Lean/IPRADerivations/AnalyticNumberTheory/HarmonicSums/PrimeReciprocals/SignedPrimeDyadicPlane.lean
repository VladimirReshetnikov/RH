import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeConstantPlane
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeIndexedResidual
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimePowerMixed

/-! # Uniform lower comparison from an upper bound on the dyadic exponent

Each increase in the exponent costs exactly two copies of the main
multiplicity times the clearing power at the prime two. No non-dyadic
prime incurs a loss. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis.RationalScaleValuation (val_power)
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_congr)
open FactorVector (subst_val)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalDeterminantProduct (primeMajorant)
open Primes (prime)
open Valuation (val)
open ValuationMul (val_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Δ : List (Fm PTm 1)}

def dyadicCharge (ℓ Q T c H J h k : PTm n) :=
  ZT.ofNat two * (ZT.ofNat h * (ZT.ofNat (val ℓ Q + two*val ℓ T) +
    ZT.ofNat c*(ZT.ofNat (val ℓ (succ (pred H))) - ZT.ofNat (J*val ℓ two))) +
    ZT.ofNat (k*val ℓ T))

def dyadicColumn (Q T c H J h k : PTm 1) : ZB :=
  let z := dyadicCharge (var 0) (Syn.shift Q) (Syn.shift T) (Syn.shift c)
    (Syn.shift H) (Syn.shift J) (Syn.shift h) (Syn.shift k)
  ⟨z.pos,z.neg⟩

theorem dyadic_charge_mono {ℓ j J : PTm n} (Q T c H h k : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ)
    (hj : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] zle (dyadicCharge ℓ Q T c H J h k)
      (ZT.ofNat two * planeCharge ℓ Q T c (pred (pw two j)) (pred H) h k) := by
  have e := (val_congr ℓ (Common.pos_of_one_le (pw_one_le Common.one_le_two j)).eqSymm).eqTrans
    (val_power ℓ two j hp Common.one_le_two)
  unfold dyadicCharge planeCharge entryCharge
  ipra_zle 𝔞 (two*h*c*val ℓ two)*sl hj with -𝔞 (two*h*c)*natEq e

theorem read_dyadic (Q T c H J h k : PTm 1) (ℓ x : PTm n) :
    (pull (dyadicColumn Q T c H J h k)).val ℓ x =
      dyadicCharge ℓ (scalarAt Q (sndT x)) (scalarAt T (sndT x)) (scalarAt c (sndT x))
        (scalarAt H (sndT x)) (scalarAt J (sndT x)) (scalarAt h (sndT x)) (scalarAt k (sndT x)) := by
  dsimp only [pull,ZB.val,dyadicColumn]
  rw [inst2_sndB,inst2_sndB]
  change (dyadicCharge _ _ _ _ _ _ _ _).subst ![ℓ,sndT x] = _
  have read (a : PTm 1) : Syn.subst ![ℓ,sndT x] (Syn.shift a) = scalarAt a (sndT x) := by
    unfold scalarAt
    rw [Syn.subst_shift]
    congr 1
    funext i
    fin_cases i
    rfl
  simp only [dyadicCharge,ZT.subst_ofNat,ZT.subst_add,ZT.subst_mul,ZT.subst_sub,subst_val,
    PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_pred,PTm.subst_zero,one,two,
    Syn.subst_var,Matrix.cons_val_zero,read]

theorem dyadic_column_le (Q T c H J h k N j : PTm 1)
    (hj : Δ ⊢[PRAAx] le j (atIndex J)) :
    let F := planeFees (atIndex Q) (atIndex T) (atIndex c)
      (Syn.shift (pred (pw two j))) (Syn.shift (pred (atIndex H))) (atIndex h) (atIndex k)
    Δ ⊢[PRAAx] primeMajorant (pull (dyadicColumn Q T c H J h k)) (combine F F one) N := by
  intro F
  unfold primeMajorant
  ipra_enter [_hi,hp] with [hj]
  ipra_scope ℓ sh Ξ
  have eq := double_plane (Γ := Ξ) (atIndex Q) (atIndex T) (atIndex c)
    (pred (pw two j)) (pred (atIndex H)) (atIndex h) (atIndex k) ℓ (var 1)
  rw [read_dyadic]
  refine zle_congr rfl eq.symm ?_
  simp only [atIndex,scalarAt,Syn.subst_subst,subst_sndT,Syn.subst_var,
    PTm.subst_pred,pw,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero] at hj ⊢
  rw [show Syn.subst (fun i => var i.succ) j = Syn.subst (fun _ => var 1 : Fin 1 → PTm 2) j by
    congr 1; funext i; fin_cases i; rfl] at hj
  exact dyadic_charge_mono _ _ _ _ _ _ hp hj

#print axioms dyadic_charge_mono
#print axioms read_dyadic
#print axioms dyadic_column_le

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
