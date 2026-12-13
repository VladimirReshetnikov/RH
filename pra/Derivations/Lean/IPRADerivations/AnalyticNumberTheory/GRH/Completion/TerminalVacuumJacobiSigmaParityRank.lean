import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityDecode

/-! The symmetric signed interval of radius L and the consecutive indices below 2L+1 are explicitly interchangeable. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open RationalIntegerNormalization (positivePart negativePart positivePart_congr negativePart_congr
  parts_value subst_positivePart subst_negativePart)
open TerminalVacuumJacobiIndex (mode stepIndex subst_mode)
open TerminalVacuumJacobiSigmaParityInverse (bit first second comesFrom readback cover)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def count (L : PTm n) := succ (L+L)
def rank (L : PTm n) (x : ZT n) := monus (L+positivePart x) (negativePart x)
ipra_subst count
ipra_subst rank [subst_positivePart,subst_negativePart]

theorem bound (L k : PTm n) (h : Γ ⊢[PRAAx] lt k (count L)) :
    Γ ⊢[PRAAx] le (zabs (⟨k,L⟩ : ZT n)) L := by
  have fit : Γ ⊢[PRAAx] le k (L+L) := (succ_monus_succ _ _).eqSymm.eqTrans h
  refine .orE (le_total k L) ?_ ?_
  · exact le_congr ((congrAdd Prf.hyp0 (.eqRefl (monus L k))).eqTrans (zero_add _)).eqSymm
      (.eqRefl _) (Common.monus_le_self L k)
  · ipra_branch high with [fit]
    have read := eq_add_of_le high
    have p : le L k :: Γ ⊢[PRAAx] le (monus k L) L := by
      exact le_of_add_le_add_right (le_congr (read.eqTrans (add_comm _ _)) (.eqRefl _) fit)
    exact le_congr ((congrAdd (.eqRefl _) high).eqTrans (add_zero _)).eqSymm (.eqRefl _) p

theorem encode (L : PTm n) (x : ZT n) (h : Γ ⊢[PRAAx] le (zabs x) L) :
    Γ ⊢[PRAAx] lt (rank L x) (count L) ⋏ ZT.eq x (⟨rank L x,L⟩ : ZT n) := by
  have p : Γ ⊢[PRAAx] le (positivePart x) L := le_trans (le_add_right _ _) h
  have q : Γ ⊢[PRAAx] le (negativePart x) L := le_trans (le_add_left _ _) h
  have fit : Γ ⊢[PRAAx] le (negativePart x) (L+positivePart x) := le_trans q (le_add_right _ _)
  have e : Γ ⊢[PRAAx] L+positivePart x ≐ negativePart x + rank L x := eq_add_of_le fit
  have z := parts_value (Γ := Γ) x
  have raw : Γ ⊢[PRAAx] ZT.eq (⟨positivePart x,negativePart x⟩ : ZT n) (⟨rank L x,L⟩ : ZT n) :=
    (add_comm _ _).eqTrans (e.eqTrans (add_comm _ _))
  have code : Γ ⊢[PRAAx] ZT.eq x (⟨rank L x,L⟩ : ZT n) := by ipra_lc ZT.toZ_eq raw-ZT.toZ_eq z
  exact .andI ((succ_monus_succ _ _).eqTrans
    (le_trans (Common.monus_le_self _ _) (add_le_add_left L p))) code

theorem inverse (L k : PTm n) (x : ZT n) (h : Γ ⊢[PRAAx] lt k (count L))
    (e : Γ ⊢[PRAAx] ZT.eq x (⟨k,L⟩ : ZT n)) :
    Γ ⊢[PRAAx] rank L x ≐ k := by
  have fit := le_congr (zabs_congr (ZT.toZ_eq e).symm) (.eqRefl _) (bound L k h)
  have a : Γ ⊢[PRAAx] x.pos+L ≐ rank L x+x.neg := (encode L x fit).andE₂
  have b : Γ ⊢[PRAAx] x.pos+L ≐ k+x.neg := e
  ipra_lc natEq b-natEq a

#print axioms bound
#print axioms encode
#print axioms inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRank
