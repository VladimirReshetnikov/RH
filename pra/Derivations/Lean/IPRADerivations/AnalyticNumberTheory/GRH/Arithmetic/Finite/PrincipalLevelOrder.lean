import IPRADerivations.DiophantineNumberTheory.BinaryQuadraticForms.OrderNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelComputedNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkPrincipal
import IPRADerivations.Core.Conjunction
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! Read the computed principal level in the quadratic order of discriminant −d. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelOrder

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_left)
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.BinaryQuadraticForms (conjugate_norm discriminant_eq)
open PrincipalLevelComputedNorm (classCount class_count_eq normData principalProduct)
open PrincipalLevelComputedRows (computedRows)
open PrincipalLevelPrimeWindowScan (parameters seedTerm windowPrime)
open PrincipalLevelSplitRoot (formConstant form_constant_eq)
open PrincipalLevelWindowNorm (stateAt)
open SpreadLinkPrincipal (classes first second)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The norm witness at the collision used for both prime selectors. -/
def piMBar (d Q b W : PTm n) : QT n :=
  let x := parameters Q b W d
  let H := classCount d Q b W
  let s := computedRows windowPrime seedTerm
  let u := stateAt s (Pigeonhole.phpI classes H x) x
  let v := stateAt s (Pigeonhole.phpJ classes H x) x
  ⟨PrincipalLevelReducedNorm.first u v, PrincipalLevelReducedNorm.second u v⟩

/-- The generator used at the chosen places is the conjugate of the witness. -/
def piM (d Q b W : PTm n) : QT n := QT.conj (ZT.ofNat one) (piMBar d Q b W)

/-- The ordered prime factors, coprimality, discriminant and norm all refer to
the same selected pair. No positivity assumption on Q is needed. -/
theorem order_data (d Q b W : PTm n) (data : Γ ⊢[PRAAx] normData d Q b W)
    (h4 : Γ ⊢[PRAAx] dvd ((two*two)*d) Q) (hd : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    let p := first d Q b W
    let q := second d Q b W
    let M := principalProduct d Q b W
    let a := -ZT.ofNat (formConstant d)
    Γ ⊢[PRAAx] prime p ⋏ prime q ⋏ lt p q ⋏ le one M ⋏ gcd M Q ≐ one ⋏ gcd d M ≐ one ⋏
      ZT.eq (TraceForm.disc a (ZT.ofNat one)) (-ZT.ofNat d) ⋏
      ZT.eq (HermitianForms.norm a (ZT.ofNat one) (piM d Q b W)) (ZT.ofNat M) := by
  intro p q M a
  dsimp only [normData] at data
  ipra_rcases data as ⟨hlt,⟨hp,rp⟩,⟨hq,rq⟩,_,_,hn⟩
  have cop : Γ ⊢[PRAAx] gcd M Q ≐ one :=
    coprime_mul_left (Gcd.coprime_of_rem_one rp) (Gcd.coprime_of_rem_one rq)
  have div := dvd_trans_all (dvd_of_multiple (mul_comm (two*two) d)) h4
  have hc := Gcd.coprime_divisors (Gcd.coprime_symm cop) div (dvd_refl M)
  have eq := form_constant_eq d hd
  have read : Γ ⊢[PRAAx] inst1 (formConstant seedTerm) (parameters Q b W d) ≐ formConstant d :=
    Common.mul_cancel_eq (Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two))
      ((class_count_eq d Q b W hd).eqTrans eq)
  have pp := prime_of_test hp
  have pq := prime_of_test hq
  have hm := Common.one_le_mul p q
    (le_trans Common.one_le_two pp.andE₁) (le_trans Common.one_le_two pq.andE₁)
  exact ipra_and [pp,pq,hlt,hm,cop,hc,discriminant_eq d hd,
    conjugate_norm _ _ M (piMBar d Q b W) read hn]

#print axioms order_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelOrder
