import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPointFactors
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationQuotient

/-! # The translation index of two rational points

Both coefficient words are recovered at the computed index. The listed
pair acts like the supplied pair on the full regular matrices at every
prime power of the working modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 43000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicFrame (pairedBasis)
open RationalDoubleCoset (isometricPoint)
open RationalKrylovMatrix (krylov)
open RationalQuadratic (basisScale)
open RationalStarAlgebraTraceForm (basisTraceGram)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2}
  {E a C Q P T X D R U V t u K : PTm n}

def listedActions (A B : QBody) (Q P U V d L H K x : PTm n) :=
  let i := translationIndex A B Q P U V d L H K x
  let y := translationRep Q P U V d L H K i
  lt i (translationCount Q P U V d L H K) ⋏
    y ≐ localWords A B Q P U V d K x ⋏
    unitaryFactors residueLeft residueRight Q P U V d L H K y ⋏
    sameActions A B residueLeft residueRight Q P U V d K x y

theorem listed_actions {A B : QBody} {d L H x : PTm n} (hP : Γ ⊢[PRAAx] le one P)
    (hk : Γ ⊢[PRAAx] le one K) (f : Γ ⊢[PRAAx] unitaryFactors A B Q P U V d L H K x) :
    Γ ⊢[PRAAx] listedActions A B Q P U V d L H K x := by
  let i := translationIndex A B Q P U V d L H K x
  have r := translation_rank A B Q P U V d L H K x hP hk f
  have q := (translation_quotient A B Q P U V d L H K x i hP hk).impE f
  have y := q.andE₂.impE r.andE₁
  exact .andI r.andE₁ (.andI r.andE₂ (.andI y.andE₁ (y.andE₂.iffMp (.eqRefl i))))

theorem point_translation (d : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (g : Γ ⊢[PRAAx] pairedBasis E a C Q P T X)
    (f : Γ ⊢[PRAAx] isometricPoint F E a (basisTraceGram E C (two*phi P)) U (two*phi P) D t)
    (r : Γ ⊢[PRAAx] isometricPoint G E a (basisTraceGram E C (two*phi P)) V (two*phi P) R u) :
    let m := phi P
    let J := krylov T X m
    Γ ⊢[PRAAx] listedActions (targetPoint F) (sourcePoint G) Q P U V d
      (basisScale F J U m D t) (basisScale G J V m R u) K (pointPair J m U V D t R u) :=
  listed_actions g.andE₁ hk (point_factors d K g f r)

#print axioms listed_actions
#print axioms point_translation

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
