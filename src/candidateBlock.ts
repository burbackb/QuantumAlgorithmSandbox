// Register-level operations supported by the Lean machine. Widths stay symbolic.
export type Width = number | 'inputWidth' | 'outputWidth'
type Register = { name: string; width: Width; bits: string; scalar: boolean }
type Step = { kind: 'H' | 'X'; reg: number; each: boolean; index?: number }
  | { kind: 'query'; address: number; target: number }
export type CandidateBlock = { registers: Register[]; steps: Step[]; readout: number }
