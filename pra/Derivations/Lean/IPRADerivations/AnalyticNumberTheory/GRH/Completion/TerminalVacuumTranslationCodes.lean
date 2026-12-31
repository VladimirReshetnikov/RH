import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationCodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCommonTranslation

/-! # Ordinary support and character estimates from two integers

Use the same two matrix readers for every pair of words. The
unitary hypothesis now consists of the two constant-column
identities at a single modulus. The general packing theorem
supplies bounded words for every admissible residue family. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (LevelData workingModulus working_base_positive digit_modulus_positive
    residueLeft residueRight readerTests reader_tests_iff)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumNegativeNorm (sixth)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def codedTranslation (f g : PTm 2) (U V a b L H M r z y B s i t j q p n₀ : PTm n) (π : QT n) :=
  let P := conductor a b
  let K := workingModulus P (L*H) one M
  readerTests (num 2310) P U V (sixth a b) L H K r z K zero ⟶
    commonResult f g residueLeft residueRight U V a b L H M (pairT r z) y B s i t j q p n₀ π

theorem coded_translation (f g : PTm 2) (U V a b L H M r z y B s i t j q p n₀ : PTm n)
    (π : QT n) (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H)
    (data : LevelData Γ (num 2310) (conductor a b) M (a+b+num 3) π) :
    Γ ⊢[PRAAx] codedTranslation f g U V a b L H M r z y B s i t j q p n₀ π := by
  have h := common_translation f g residueLeft residueRight U V a b L H M (pairT r z)
    y B s i t j q p n₀ π hl hh data
  have hk := digit_modulus_positive _ _ _ data.conductor (Common.one_le_mul L H hl hh)
    (working_base_positive one M (le_refl _) data.positive)
  have e := reader_tests_iff (num 2310) (conductor a b) U V (sixth a b) L H _ r z data.conductor hk
  exact .impI (h.wk.impE (e.wk.iffMpr .hyp0))

theorem coded_translation_closed (S : Inputs) (w : PTm 1) (f g : PTm 2)
    (U V a b L H r z y B s i t j q p n₀ : PTm 1) :
    let o := ordinaryInputs S
    let x := levelThreshold S w
    let Q := progressionModulus o.leftModulus o.twist x
    let m := cofinalBase o x w
    let v := windowWidth o x w
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (codedTranslation f g U V a b (succ L) (succ H) (principalProduct o.twist Q m v)
        r z y B s i t j q p n₀ (piM o.twist Q m v)) :=
  closeUniv 1 (coded_translation f g U V a b _ _ _ r z y B s i t j q p n₀ _
    (Common.one_le_succ L) (Common.one_le_succ H)
    (SpreadRamifiedIndex.level_data (ordinaryInputs S) (levelThreshold S w) w (num 2310) a b
      rfl ordinary_sources (le_refl _) ordinary_progression ordinary_constant))

#print axioms coded_translation
#print axioms coded_translation_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
