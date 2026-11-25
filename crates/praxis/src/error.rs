//! Errors.

use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The parameters are not admissible.
    BadParams(String),
    /// The system does not have the shape of the parameters.
    ShapeMismatch,
    /// The assignment is not a witness of the system.
    NotWitness,
    /// Decryption failed: `xi_key(w) = 0`, or the search found no integer.
    DecryptFailed,
    /// The ciphertext bytes are malformed.
    Malformed(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::BadParams(m) => write!(f, "bad parameters: {m}"),
            Error::ShapeMismatch => write!(f, "the system does not match the parameters"),
            Error::NotWitness => write!(f, "the assignment is not a witness"),
            Error::DecryptFailed => write!(f, "decryption failed"),
            Error::Malformed(m) => write!(f, "malformed ciphertext: {m}"),
        }
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;
