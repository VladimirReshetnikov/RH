import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityPrecision

/-! The centered Jacobi parametrization by a direction and a natural number has an explicit signed inverse, including at its central index. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityDecode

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

def offset (N : PTm n) (b i : ZT n) := i + quotient b N
def number (N : PTm n) (b i : ZT n) :=
  positivePart (offset N b i) + pred (negativePart (offset N b i))
def side (N : PTm n) (b i : ZT n) := sg (negativePart (offset N b i))
ipra_subst offset [subst_quotient,ZT.subst_add]
ipra_subst number [subst_positivePart,subst_negativePart]
ipra_subst side [sg,subst_negativePart]

theorem inverse (back : Bool) (N j : PTm n) (b i : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq i (mode back N b j)) :
    Γ ⊢[PRAAx] side N b i ≐ bit back ⋏ number N b i ≐ j := by
  have e : Γ ⊢[PRAAx] ZT.eq (offset N b i) (stepIndex back j) := by
    ipra_lc [offset,mode] ZT.toZ_eq h
  have p := positivePart_congr e
  have q := negativePart_congr e
  cases back
  · have u := p.eqTrans (monus_zero j)
    have v := q.eqTrans (zero_monus j)
    exact .andI ((Common.congrSg v).eqTrans sg_zero)
      ((congrAdd u ((congrPred v).eqTrans pred_zero)).eqTrans (add_zero j))
  · have u := p.eqTrans (zero_monus (succ j))
    have v := q.eqTrans (monus_zero (succ j))
    exact .andI ((Common.congrSg v).eqTrans (sg_succ j))
      ((congrAdd u ((congrPred v).eqTrans (pred_succ j))).eqTrans (zero_add j))

private theorem origin (x : ZT n) (q : Γ ⊢[PRAAx] negativePart x ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq x (stepIndex false (positivePart x+pred (negativePart x))) := by
  have e := (congrAdd (.eqRefl (positivePart x)) ((congrPred q).eqTrans pred_zero)).eqTrans (add_zero _)
  have p := parts_value (Γ := Γ) x
  have a : Γ ⊢[PRAAx] ZT.eq (⟨positivePart x,negativePart x⟩ : ZT n)
      (stepIndex false (positivePart x+pred (negativePart x))) :=
    congrAdd e.eqSymm q.eqSymm
  ipra_lc ZT.toZ_eq a-ZT.toZ_eq p

private theorem negative (x : ZT n)
    (q : Γ ⊢[PRAAx] negativePart x ≐ succ (pred (negativePart x))) :
    Γ ⊢[PRAAx] ZT.eq x (stepIndex true (positivePart x+pred (negativePart x))) := by
  have p : Γ ⊢[PRAAx] positivePart x ≐ zero := by
    refine .orE (le_total x.pos x.neg) Prf.hyp0 ?_
    have e := q.wk.eqSymm.eqTrans (show le x.neg x.pos :: Γ ⊢[PRAAx] negativePart x ≐ zero from Prf.hyp0)
    exact lt_irrefl zero _ (le_congr (.eqRefl _) e (zero_lt_succ _))
  have r := (congrAdd p (.eqRefl (pred (negativePart x)))).eqTrans (zero_add _)
  have t := q.eqTrans (congrSucc r).eqSymm
  have z := parts_value (Γ := Γ) x
  simp only [stepIndex,if_true]
  have a : Γ ⊢[PRAAx] ZT.eq (⟨positivePart x,negativePart x⟩ : ZT n)
      (-(ZT.ofNat (succ (positivePart x + pred (negativePart x))))) :=
    congrAdd p t.eqSymm
  ipra_lc ZT.toZ_eq a-ZT.toZ_eq z

private theorem recover (back : Bool) (N : PTm n) (b i : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq (offset N b i) (stepIndex back (number N b i))) :
    Γ ⊢[PRAAx] ZT.eq i (mode back N b (number N b i)) := by
  ipra_lc [mode,offset] ZT.toZ_eq h

theorem decode (N : PTm n) (b i : ZT n) :
    Γ ⊢[PRAAx] ZT.eq i (mode false N b (number N b i)) ⋎
      ZT.eq i (mode true N b (number N b i)) := by
  refine .orE (zero_or_succ (negativePart (offset N b i))) (.orI₁ ?_) (.orI₂ ?_)
  · exact recover false N b i (origin (offset N b i) Prf.hyp0)
  · exact recover true N b i (negative (offset N b i) Prf.hyp0)

#print axioms inverse
#print axioms decode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityDecode
