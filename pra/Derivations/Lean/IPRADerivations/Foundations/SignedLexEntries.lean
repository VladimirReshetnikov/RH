import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.BoundedInduction

/-! # Lexicographic comparison of signed entries

The program f reads entry i from X. A comparison at i only
matters when all preceding entries agree as integers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedLex

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : ZT 2} {X Y Z d i j : PTm n}

def entry (f : ZT 2) (X i : PTm n) : ZT n := ⟨inst2 f.pos i X, inst2 f.neg i X⟩

def same (f : ZT 2) (X Y i : PTm n) := ZT.eq (entry f X i) (entry f Y i)
def weak (f : ZT 2) (X Y i : PTm n) := zle (entry f X i) (entry f Y i)

def agree (f : ZT 2) (X Y d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ same f (Syn.shift X) (Syn.shift Y) (var 0))

def lex (f : ZT 2) (X Y d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ agree f (Syn.shift X) (Syn.shift Y) (var 0) ⟶
    weak f (Syn.shift X) (Syn.shift Y) (var 0))

ipra_subst same [entry,ZT.eq,subst_inst2]
ipra_subst weak [entry,zle,subst_inst2]
ipra_subst agree [subst_same]
ipra_subst lex [subst_agree,subst_weak]

theorem agree_at (h : Γ ⊢[PRAAx] agree f X Y d) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] same f X Y i := by
  ipra_elim h at i with [hi] using [agree,subst_same]

theorem lex_at (h : Γ ⊢[PRAAx] lex f X Y d) (hi : Γ ⊢[PRAAx] lt i d)
    (eq : Γ ⊢[PRAAx] agree f X Y i) :
    Γ ⊢[PRAAx] weak f X Y i := by
  ipra_elim h at i with [hi,eq] using [lex,subst_agree,subst_weak]

theorem agree_dec (f : ZT 2) (X Y d : PTm n) :
    Γ ⊢[PRAAx] agree f X Y d ⋎ neg (agree f X Y d) := by
  ipra_bdec using [subst_agree,subst_same]

#print axioms agree_at
#print axioms lex_at
#print axioms agree_dec

end LeanProofs.IPRA.Foundations.SignedLex
