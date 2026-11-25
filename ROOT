session Polynomial_Products in "Mathematics/Polynomial" = "HOL-Computational_Algebra" +
  options [document = false]
  theories [document = true]
    Cyclic_Power_Domains
    Polynomial_Root_Products
    Constraint_Composition_Algebra

session Code_Proximity_Library in "Mathematics" = "HOL" +
  options [document = false]
  sessions "HOL-Library"
  theories [document = true]
    Dyadic_Arithmetic
    Code_Proximity
    Indexed_Lists

session FRI_Mathematics in "Mathematics/FRI" = "Code_Proximity_Library" +
  options [document = false]
  sessions "HOL-Computational_Algebra" "HOL-Probability" "Evidence_Probability" "Polynomial_Products" "Polynomial_Interpolation"
  theories [document = true]
    Modulo_Arithmetic
    Affine_Polynomial_Reconstruction
    Affine_Challenge_Bounds
    Binary_Correlated_Agreement
    Paired_Fold_Soundness
    Multiround_Fold_Soundness
    Finite_Code_Distance
    Polynomial_Evaluation_Codes
    Polynomial_Parity

session Evidence_Probability in "Probability" = "HOL" +
  options [document = false]
  sessions "HOL-Probability" "HOL-Library" "Deterministic_Evidence"
  theories [document = true]
    Native_State_Interface
    Supported_State_Iteration
    Replay_Mixtures
    Finite_Path_Scores
    Guarded_Potential_Accounting
    Replay_Reduction
    State_Probability_Bounds
    State_Iteration_Evidence
    Uniform_Oracle_Bounds

session Oracle_Accounting in "CryptHOL" = "Evidence_Probability" +
  options [document = false]
  sessions "CryptHOL"
  theories [document = true]
    Stateful_Oracle_Accounting
    Oracle_Replay
    Logged_Oracle_Execution
    Adaptive_Replay_Reduction
    Merkle_Collision_Reduction

session Stark_Core in "Core" = "Berlekamp_Zassenhaus" +
  options [document = false]
  sessions "HOL-Probability" "Code_Proximity_Library" "Evidence_Probability"
  theories [document = true]
    Stark

session Stark_Polynomial_Compatibility in "Bridges" = "Stark_Core" +
  options [document = false]
  sessions "Polynomial_Products"
  theories [document = true]
    Polynomial_Root_Product_Bridge

session Stark_Completeness in "Completeness" = "Stark_Core" +
  options [document = false]
  sessions "Stark_Polynomial_Compatibility"
  theories [document = true]
    Completeness_Verifier

session Stark_Examples in "Examples" = "Stark_Core" +
  options [document = false]
  theories [document = true]
    Square_Sequence
    Prime_Field_Bridge
    Square_Sequence_Workload
    Prime_192_Replay
    Prime_192_Certificate
    Prime_Field_192

session Stark in "Soundness" = "Stark_Core" +
  options [document = false]
  sessions "HOL-Probability" "CryptHOL" "Code_Proximity_Library" "Deterministic_Evidence" "Evidence_Probability" "FRI_Mathematics" "Oracle_Accounting" "Polynomial_Products" "Stark_Completeness" "Stark_Polynomial_Compatibility" "Stark_Examples"
  theories [document = true]
    "Stark_Examples.Square_Sequence"
    Publication_Manifest

session Stark_Execution in "Execution" = "Stark_Core" +
  options [document = false]
  sessions "Stark_Examples" "Crypto_Standards" "Elimination_Of_Repeated_Factors" "Pratt_Certificate"
  theories [document = true]
    Stark_Execution_Square
    Stark_Execution_Square_192
