-- D1 schema for SSH-signed submission queue (submit-api)
-- Apply locally:  wrangler d1 execute unsolved-submissions --local --file=schema.sql
-- Apply remotely: wrangler d1 execute unsolved-submissions --remote --file=schema.sql

CREATE TABLE IF NOT EXISTS submissions (
  id TEXT PRIMARY KEY,
  github_user TEXT NOT NULL,
  problem_id TEXT NOT NULL,
  payload_sha256 TEXT NOT NULL,
  payload_json TEXT NOT NULL,
  key_type TEXT NOT NULL,
  status TEXT NOT NULL DEFAULT 'pending' CHECK (status IN ('pending', 'accepted', 'rejected')),
  reason TEXT,
  commit_sha TEXT,
  created_at TEXT NOT NULL,
  updated_at TEXT NOT NULL
);

CREATE UNIQUE INDEX IF NOT EXISTS idx_submissions_problem_hash
  ON submissions (problem_id, payload_sha256);

CREATE INDEX IF NOT EXISTS idx_submissions_status_created
  ON submissions (status, created_at);

CREATE INDEX IF NOT EXISTS idx_submissions_user_created
  ON submissions (github_user, created_at);
