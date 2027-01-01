import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleConstant
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIntegralCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix

/-! Extend the source list by constant polynomials for signed
integers. The two parts of a signed code give an address in the
same pool as the translate packets. The reading is exact at
every mesh, with no root accuracy requirement. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append append_length append_right)
open RationalIntegerNormalization (integerCode subst_integerCode)
open SourceCoefficientReductionSignedScalar (signed)
open TerminalGeneratorProjection (subst_target)
open TerminalLatticeCyclic (scale_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def libraryBody : PTm 2 :=
  constantRow (integerCode (⟨fstT (var 0),sndT (var 0)⟩ : ZT 2)) (var 1)

def library (L m N : PTm n) := append L (sequence libraryBody (succ (pairT N N)) m)
def literal (L p q : PTm n) := length L + pairT p q

ipra_subst library
ipra_subst literal

theorem literal_row (L m N p q : PTm n) (hp : Γ ⊢[PRAAx] le p N) (hq : Γ ⊢[PRAAx] le q N) :
    let C := library L m N
    Γ ⊢[PRAAx] entry C (rem (literal L p q) (succ (length C))) ≐
      constantRow (integerCode (⟨p,q⟩ : ZT n)) m := by
  intro C
  let A := sequence libraryBody (succ (pairT N N)) m
  have i := Order.lt_succ_of_le (pairT_mono hp hq)
  have b : Γ ⊢[PRAAx] lt (pairT p q) (length A) := lt_congr (.eqRefl _) (sequence_length _ _ _).eqSymm i
  have u : Γ ⊢[PRAAx] lt (literal L p q) (length C) :=
    lt_congr (.eqRefl _) (append_length L A).eqSymm (by unfold literal; ipra_le sl b)
  have w := lt_of_lt_of_le u (le_succ_self _)
  have z := Foundations.FiniteSetExponential.rem_of_lt (Common.pos_of_one_le (Common.one_le_succ _)) w
  refine (Foundations.SequenceComposition.entry_congr (.eqRefl _) z).eqTrans
    ((append_right b).eqTrans ((sequence_decode libraryBody (x := m) i).eqTrans ?_))
  ipra_eval [libraryBody,subst_constantRow,subst_integerCode,ZT.subst]

theorem literal_value (F m L N u i p q : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hp : Γ ⊢[PRAAx] le p N) (hq : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target (get (pool F m (library L m N) u) (literal L p q)) m i ≐ signed p q := by
  ipra_rw [pool_at F m (library L m N) u (literal L p q),literal_row L m N p q hp hq]
    using [subst_target,subst_samples]
  exact (unscaled _ _ _ _ i (scale_positive _ _ _) hi).eqTrans
    (constant_value _ _ _ (le_trans (Common.one_le_succ _) hi))

#print axioms literal_row
#print axioms literal_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
