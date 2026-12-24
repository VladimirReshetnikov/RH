import IPRADerivations.Core.SubstCommand
import IPRADerivations.Foundations.SignedSumLemmas

/-! # A signed finite sum with four parameters

The body has five free variables. The first is the running index.
Both component sums use the same two pairs of parameters. The step
law gives ordinary substitution in the original body. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedParameterSum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pack (f : PTm 5) : PTm 2 :=
  Syn.subst ![var 0,fstT (fstT (var 1)),sndT (fstT (var 1)),
    fstT (sndT (var 1)),sndT (sndT (var 1))] f

private theorem read (f : PTm 5) (a b c d j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pack f) j (pairT (pairT a b) (pairT c d)) ≐
      Syn.subst ![j,a,b,c,d] f := by
  simp only [inst2,pack,Syn.subst_subst,subst_vecCons,subst_vecEmpty,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact Prf.eqCongr f (fun i => by
    fin_cases i
    · exact .eqRefl _
    · exact (fst_pair _ _).fstE
    · exact (fst_pair _ _).sndE
    · exact (snd_pair _ _).fstE
    · exact (snd_pair _ _).sndE)

def sum (f : ZT 5) (a b c d j : PTm n) :=
  (⟨pack f.pos,pack f.neg⟩ : ZB).sum j (pairT (pairT a b) (pairT c d))

ipra_subst sum [ZB.subst_sum]

theorem initial (f : ZT 5) (a b c d : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (sum f a b c d zero) (ZT.ofNat zero) :=
  ZT.eq_of_parts (sum_zero _ _) (sum_zero _ _)

theorem step (f : ZT 5) (a b c d j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (sum f a b c d (succ j)) (sum f a b c d j + f.subst ![j,a,b,c,d]) := by
  have part (u : PTm 5) := (sum_succ' (Γ := Γ) (pack u) j (pairT (pairT a b) (pairT c d))).eqTrans
    (congrAdd (.eqRefl _) (read u a b c d j))
  exact ZT.eq_of_parts (part f.pos) (part f.neg)

#print axioms subst_sum
#print axioms initial
#print axioms step

end LeanProofs.IPRA.Foundations.SignedParameterSum
