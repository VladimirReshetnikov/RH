import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowSquareLift
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterDigits

/-! Exact identity digits on the conductor reduction kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealCharacterKernel

open_ipra
open ChangedLevelExponentPacketValidity (source_support_at)
open ChangedLevelUnitProducts (unit_rem_product)
open GeneratedCharacterSquare (squareSourceDigit)
open GeneratedExponentTables (count rawAt)
open GeneratedRealCharacterDigits (squarePrincipal principal_square_at)
open RawCharacterVerifier (nonzeroT)
open RawExponentTableProgram (rawDigit subst_rawDigit totientT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

/-- A generated character whose square is principal is trivial on every
unit in the kernel of reduction to (M^2). -/
theorem kernel_digit (M k o u : PTm n) (hM : Γ ⊢[PRAAx] le one M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le one k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (hSquare : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) (hu : Γ ⊢[PRAAx] rem u (M*M) ≐ one) :
    let P := pw M k
    Γ ⊢[PRAAx] rawDigit (rawAt P o) (totientT P) (rem u P) ≐ one := by
  let P := pw M k
  let x := PrimeWindowSquareLift.root M k u
  let r := rem (x*x) P
  let a := rawDigit (rawAt P o) (totientT P) r
  have hP := Common.pos_of_one_le (pw_one_le hM k)
  have data := PrimeWindowSquareLift.root_spec M k u hM h4 hk hu
  have small : Γ ⊢[PRAAx] le a one := principal_square_at P o x hSquare data.andE₁
  have unit := (unit_rem_product x x hP).andE₂.impE (.andI data.andE₂.andE₁ data.andE₂.andE₁)
  have hr := (div_mod_at (x := x*x) hP).andE₂
  have bit : Γ ⊢[PRAAx] nonzeroT a ≐ one := (source_support_at P o r ho hr).eqTrans (eqb_of_eq unit)
  have ea : Γ ⊢[PRAAx] a ≐ one := (zero_or_succ a).orE
    (succ_ne_zero' _ (bit.wk.eqSymm.eqTrans (Common.eqb_compl_zero_of_eq Prf.hyp0)))
    (le_antisymm small.wk (Common.one_le_of_pos Prf.hyp0))
  have congr : Γ ⊢[PRAAx] a ≐ rawDigit (rawAt P o) (totientT P) (rem u P) := by
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl _, .eqRefl _, data.andE₂.andE₂] using [subst_rawDigit]
  exact congr.eqSymm.eqTrans ea

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealCharacterKernel
