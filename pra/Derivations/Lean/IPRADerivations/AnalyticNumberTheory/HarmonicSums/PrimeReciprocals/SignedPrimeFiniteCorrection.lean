import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalFiniteFamily
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeChain

/-! # Restrict a chain correction to the tested primes

The two triangular models and their scalar base stay unchanged.
For each individual lift the restriction preserves its local charge
and supplies an integral tail. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open RationalFinitePart (family charges_family)
open RationalProductValues (regular subst_regular)

def Correction.restrict (d : Correction) (N : PTm 1) : Correction :=
  ⟨family d.h,d.base,pairT N d.u⟩

theorem restrict_chains {Γ : List (Fm PTm 1)} {X Y : Chain} {d : Correction}
    {a R b : ZB} {v m S N : PTm 1} (live : Γ ⊢[PRAAx] regular d.h m d.u)
    (h : Γ ⊢[PRAAx] chainTests X Y d a R b v m S N) :
    Γ ⊢[PRAAx] chainTests X Y (d.restrict N) a R b v m S N := by
  dsimp only [chainTests,Correction.restrict]
  ipra_enter [hi,hp] with [live] using [subst_regular,subst_pairT]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨left,right,same,read,scalar,costs⟩
  have paid := charges_family hp hi left.andE₂.andE₁ right.andE₂.andE₁ live costs
  exact .andI left (.andI right (.andI same (.andI read (.andI scalar paid))))

#print axioms restrict_chains

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
