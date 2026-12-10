import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalAcceptance

/-! # The actual bounded principal report family in iPRA -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalFamily

open_ipra
open ReportGridAcceptance
  (principalAt principalFamilyBitUpTo principalFamilyBit principalFamily_verify_upTo)
open CountedDiskPrincipalAcceptance (leftRootClearance report_accepts_of_root_clearance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact live row context of the divisor scan, in binder order. -/
def divisorRowContext (m U : PTm n) (Γ : List (Fm PTm n)) : List (Fm PTm (n+1)) :=
  (rem (Syn.shift m) (var 0) ≐ zero) ::
    le one (var 0) :: lt (var 0) (Syn.shift (succ U)) :: Γ.map Fm.shift

/-- Compile the two open report derivations at an arbitrary divisor index
into the original bounded executable family bit. -/
theorem family_of_rows (m U N : PTm n)
    (first : divisorRowContext m U Γ ⊢[PRAAx] principalAt (var 0) (Syn.shift N) (Syn.shift N) ≐ one)
    (second : divisorRowContext m U Γ ⊢[PRAAx] principalAt (var 0) (Syn.shift N) (two*Syn.shift N) ≐ one) :
    Γ ⊢[PRAAx] principalFamilyBitUpTo m U N ≐ one :=
  (principalFamily_verify_upTo m U N).iffMpr
    (.allI (.impI (.impI (.impI (.andI first second)))))

/-- Read the two accepted cutoffs at the same open divisor row. -/
theorem rows_of_family (m U N : PTm n) (ok : Γ ⊢[PRAAx] principalFamilyBitUpTo m U N ≐ one) :
    divisorRowContext m U Γ ⊢[PRAAx]
      (principalAt (var 0) (Syn.shift N) (Syn.shift N) ≐ one) ⋏
      (principalAt (var 0) (Syn.shift N) (two*Syn.shift N) ≐ one) :=
  (((((principalFamily_verify_upTo m U N).iffMp ok).allOpen.wk.wk.wk).impE hyp2).impE Prf.hyp1).impE Prf.hyp0

/-- It suffices to pay the actual principal left clearances at the two
cutoffs in the live divisor context of the original finite scan. -/
theorem family_of_clearances (m U N : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (first : leftRootClearance (var 0) (Syn.shift N) (Syn.shift N) (divisorRowContext m U Γ))
    (second : leftRootClearance (var 0) (Syn.shift N) (two*Syn.shift N) (divisorRowContext m U Γ)) :
    Γ ⊢[PRAAx] principalFamilyBitUpTo m U N ≐ one := by
  have size : divisorRowContext m U Γ ⊢[PRAAx] le (num 100) (Syn.shift N) := by
    simpa only [divisorRowContext,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hN.shift.wk.wk.wk
  exact family_of_rows m U N
    (report_accepts_of_root_clearance (var 0) (Syn.shift N) (Syn.shift N) Prf.hyp1 size size first)
    (report_accepts_of_root_clearance (var 0) (Syn.shift N) (two*Syn.shift N) Prf.hyp1 size
      (by ipra_le sl size + 𝔞 (Syn.shift N)) second)

/-- The full bounded divisor family is the specialization at the modulus. -/
theorem full_family_of_clearances (m N : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (first : leftRootClearance (var 0) (Syn.shift N) (Syn.shift N) (divisorRowContext m m Γ))
    (second : leftRootClearance (var 0) (Syn.shift N) (two*Syn.shift N) (divisorRowContext m m Γ)) :
    Γ ⊢[PRAAx] principalFamilyBit m N ≐ one :=
  family_of_clearances m m N hN first second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalFamily
