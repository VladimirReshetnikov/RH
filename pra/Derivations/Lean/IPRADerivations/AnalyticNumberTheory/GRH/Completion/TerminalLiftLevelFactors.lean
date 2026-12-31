import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTwistParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrimes

/-! # Prime factors of the selected terminal level

The terminal certificate supplies the two principal places and the final prime.
Reading the discriminant from the same window identifies the norm with the
product of the principal primes in the ordinary quadratic order.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.DiophantineNumberTheory.BinaryQuadraticForms (conjugate_norm)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open Primes (prime)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (normData)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM piMBar)
open PrincipalLevelPrimeWindowScan (parameters seed_read seedTerm)
open PrincipalLevelSplitRoot (formConstant)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalGainArchCofinal (level)
open TerminalRateSelected (certified)

private theorem read_coefficient {n : ℕ} {Γ : List (Fm PTm n)} (d Q b W : PTm n)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] inst1 (formConstant seedTerm) (parameters Q b W d) ≐ coefficient d := by
  have read : inst1 (formConstant seedTerm) (parameters Q b W d) =
      formConstant (inst1 seedTerm (parameters Q b W d)) := by
    simp only [inst1, formConstant, subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero]
  rw [read]
  exact Division.quo_eq_mul
    (Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two))
    ((congrAdd (seed_read Q b W d) (.eqRefl one)).eqTrans (coefficient_spec res).andE₁)

variable {Γ : List (Fm PTm 1)}

def generator (s : Inputs) (X t : PTm 1) : QT 1 :=
  piM s.twist (progressionModulus s.leftModulus s.twist X)
    (cofinalBase s X t) (windowWidth s X t)

theorem selected_factors (s : Inputs) (X t w J : PTm 1)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (cert : Γ ⊢[PRAAx] certified s X t w J) :
    let p := firstLevelPrime s X t
    let q := secondLevelPrime s X t
    let N := level s X t J
    let a := -ZT.ofNat (coefficient s.twist)
    Γ ⊢[PRAAx] prime p ⋏ prime q ⋏ lt p q ⋏ prime N ⋏
      ZT.eq (HermitianForms.norm a (ZT.ofNat one) (generator s X t)) (ZT.ofNat (p*q)) := by
  intro p q N a
  let Q := progressionModulus s.leftModulus s.twist X
  let b := cofinalBase s X t
  let W := windowWidth s X t
  have data : Γ ⊢[PRAAx] normData s.twist Q b W := cert.andE₁
  dsimp only [normData] at data
  ipra_rcases data as ⟨hlt,⟨hp,_⟩,⟨hq,_⟩,_,_,hn⟩
  exact ipra_and [prime_of_test hp,prime_of_test hq,hlt,prime_of_test cert.andE₂.andE₂.andE₁,
    conjugate_norm _ _ (p*q) (piMBar s.twist Q b W) (read_coefficient s.twist Q b W res) hn]

#print axioms selected_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
