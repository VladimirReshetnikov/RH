import ConciseIPRA.GuardedWitness
import ConciseIPRA.NativeInitializer
import ConciseIPRA.NativeIteratorSource
import ConciseIPRA.NativeMatrixFree
import ConciseIPRA.NativeMinimal
import ConciseIPRA.NativeMixedClosure
import ConciseIPRA.NativeNewestUse
import ConciseIPRA.NativeNoFixedPoint
import ConciseIPRA.NativeOneBody
import ConciseIPRA.NativeOneOccurrence
import ConciseIPRA.NativePartialDischarge
import ConciseIPRA.NativePrefix
import ConciseIPRA.NativeRawReflexive
import ConciseIPRA.NativeReversal
import ConciseIPRA.NativeRootDetermined
import ConciseIPRA.NativeSubstitutiveDischarge
import ConciseIPRA.NativeUniqueness
import ConciseIPRA.NativeVariableClauses
import ConciseIPRA.NativeWitnessComplete
import ConciseIPRA.NativeZeroClausal
import ConciseIPRA.NativeZeroEval
import ConciseIPRA.NativeZeroSeed
import ConciseIPRA.NativeZeroSource
import ConciseIPRA.NativeZeroSourceRefl
import ConciseIPRA.NativeZeroStep
import ConciseIPRA.Semantics
import ConciseIPRA.TeqClosure
import ConciseIPRA.UrReflect
import ConciseIPRA.ZeroSeedObstruction

/-!
# ConciseIPRA

This module brings all the native calculi and their interpretations into one
environment. Keep the imports above in sync with modules that have no other
importer in this library. Proofs that need a single calculus can import its
module directly.
-/
