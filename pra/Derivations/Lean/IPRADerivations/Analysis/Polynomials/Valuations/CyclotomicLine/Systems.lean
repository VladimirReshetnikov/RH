import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Source

/-!
# A family of line norm relations

Row k of D encodes (P,(A,(F,e))). Here P is a group-ring row,
A is a table of F auxiliary factors followed by a distinguished
polynomial, and e clears negative powers of the root on the line.
The separate table T stores β. Compute the initial point for each
row directly from its factor data.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open CyclotomicMultivariate (polynomial subst_polynomial original)
open RationalMatrixHorner.Multivariate (bounded subst_bounded integralPolynomial subst_integralPolynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D T s s₀ d E N K G k : PTm n}

def table (D k : PTm n) := fstT (sndT (entry D k))
def count (D k : PTm n) := fstT (sndT (sndT (entry D k)))
def clearing (D k : PTm n) := sndT (sndT (sndT (entry D k)))
ipra_subst table [subst_entry]
ipra_subst count [subst_entry]
ipra_subst clearing [subst_entry]

def systemRow (p U m H D T s s₀ d E N G k : PTm n) :=
  let P := polynomial D k
  let A := table D k
  let F := count D k
  bounded P s d E ⋏ integralPolynomial p m P d ⋏ le F s₀ ⋏
    family p U m H A N F (entry T k) ⋏ normRelation p U m P s d A N F (clearing D k) G
ipra_subst systemRow [subst_bounded,subst_integralPolynomial,subst_family,subst_normRelation,
  subst_polynomial,subst_table,subst_count,subst_entry,subst_clearing]

def systems (p U m H D T s s₀ d E N G K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ systemRow (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
    (Syn.shift D) (Syn.shift T) (Syn.shift s) (Syn.shift s₀) (Syn.shift d) (Syn.shift E)
    (Syn.shift N) (Syn.shift G) (var 0))
ipra_subst systems [subst_systemRow,Syn.subst_shift,Syn.shift_subst]

theorem systems_at (a : Γ ⊢[PRAAx] systems p U m H D T s s₀ d E N G K)
    (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] systemRow p U m H D T s s₀ d E N G k := by
  ipra_elim a at k with [hk] using [systems,subst_systemRow]

def initialPoint (p U m H D T s s₀ N C B k : PTm n) :=
  point p U m H (table D k) N (count D k) (entry T k) s s₀ C B
ipra_subst initialPoint [subst_point,subst_table,subst_count,subst_entry]

private def body : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := fstT (sndT (var (n := 2) 1))
  let c := sndT (sndT (var (n := 2) 1))
  let D := fstT (fstT b)
  let k := var (n := 2) 0
  let X := initialPoint (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    D (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b)) (fstT c) (fstT (sndT c)) (sndT (sndT c)) k
  pairT (polynomial D k) (pairT X zero)

def prepared (p U m H D T s s₀ N K C B : PTm n) :=
  sequence body K (pairT (pairT (pairT p U) (pairT m H))
    (pairT (pairT (pairT D T) (pairT s s₀)) (pairT N (pairT C B))))
ipra_subst prepared [subst_sequence]

theorem prepared_at (p U m H D T s s₀ N C B : PTm n) (hk : Γ ⊢[PRAAx] lt k K) :
    let Z := prepared p U m H D T s s₀ N K C B
    Γ ⊢[PRAAx] polynomial Z k ≐ polynomial D k ⋏
      original Z k ≐ initialPoint p U m H D T s s₀ N C B k := by
  have e : Γ ⊢[PRAAx] entry (prepared p U m H D T s s₀ N K C B) k ≐
      pairT (polynomial D k) (pairT (initialPoint p U m H D T s s₀ N C B k) zero) := by
    refine (sequence_decode _ hk).eqTrans ?_
    ipra_eval [body,subst_initialPoint,subst_polynomial]
  dsimp only [polynomial,original]
  ipra_rw [e,snd_pair]
  exact .andI (fst_pair _ _) (fst_pair _ _)

#print axioms systems_at
#print axioms prepared_at

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
