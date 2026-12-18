import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticePairedCount
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChartMarkCount

/-! # A chart bound from local ranks at two coprime moduli -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)
open RationalSplitColumn.FrameChoice (Representative)
open RationalIntegralBlocks (integerRect subst_integerRect)

structure RankMap (n : ℕ) where
  forward : PTm 2
  decode : PTm 2
  arg : PTm n

namespace FrameLattices

variable {m : ℕ} {Γ : List (Fm PTm m)} {C : FrameLattices} {K L F : PTm 2}
  {N i b n j f g u P Q x y p q z : PTm m} {T : Chart m} {U : Representative (m+1)}
  {A B : RankMap m}

theorem chart_integral (ok : Γ ⊢[PRAAx] C.individualRows T U F N z b n j f)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 F i z ≐ zero)) :
    Γ ⊢[PRAAx] integerRect T.columns (C.frameSize n T.address) n := by
  have rows : Γ ⊢[PRAAx] onRows F N z (Fm.shift (integerRect T.columns (C.frameSize n T.address) n)) := by
    refine .allI (.impI (.impI ?_))
    simpa only [Fm.shift,subst_integerRect,frameSize,PTm.subst_add,PTm.subst_mul,
      subst_inst1,Syn.shift] using (entry_reference (step_of_all ok).andE₁).andE₂
  ipra_elim rows at i with [hi,a] using [onRows,subst_inst2]

def chartRanks (C : FrameLattices) (T : Chart m) (g u n : PTm m) (K L : PTm 2)
    (q p P Q x y : PTm m) (A B : RankMap m) :=
  let M := inst1 C.motion.level T.address
  let d := C.frameSize n T.address
  let h := inst1 C.complement.degree T.address
  let G := readRect M d d g
  let J := readRect M d (d*h) u
  M ≐ q*p ⋏ localRanks K A.forward A.decode G J T.columns q d n h P x A.arg ⋏
    localRanks L B.forward B.decode G J T.columns p d n h Q y B.arg

theorem chartCount_le_of_ranks (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (cop : Γ ⊢[PRAAx] coprimeLevel q p)
    (cols : Γ ⊢[PRAAx] integerRect T.columns (C.frameSize n T.address) n)
    (ok : Γ ⊢[PRAAx] C.chartRanks T g u n K L q p P Q x y A B) :
    Γ ⊢[PRAAx] le (C.chartCount T g u n) (rank K P x * rank L Q y) :=
  stabilizerCount_le_product hq hp cop ok.andE₁
    (.andI (readRect_integer _ _ _ _) (.andI (readRect_integer _ _ _ _) cols))
    ok.andE₂.andE₁ ok.andE₂.andE₂

#print axioms chart_integral
#print axioms chartCount_le_of_ranks

end FrameLattices

end LeanProofs.IPRA.Analysis.RationalLatticeBox
